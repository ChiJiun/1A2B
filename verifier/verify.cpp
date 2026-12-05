#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// Independent checker for p = 5. Symbols are numbered 1 through c in files.
namespace {
constexpr int p = 5;
constexpr int responses = (p + 1) * (p + 1);
constexpr int win = p * (p + 1);
using Code = std::array<int, p>;
using State = std::vector<int>;
using Counts = std::array<int, responses>;

void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

int number(const std::string& token) {
    require(!token.empty() && token.find_first_not_of("0123456789") == std::string::npos,
            "expected a nonnegative decimal: " + token);
    return std::stoi(token);
}

std::vector<std::string> words(const std::string& line) {
    std::istringstream stream(line);
    std::vector<std::string> tokens;
    for (std::string token; stream >> token;) tokens.push_back(token);
    return tokens;
}

int response(const std::string& text) {
    const auto a = text.find('A');
    require(a != std::string::npos && !text.empty() && text.back() == 'B',
            "invalid response: " + text);
    const int exact = number(text.substr(0, a));
    const int misplaced = number(text.substr(a + 1, text.size() - a - 2));
    require(exact <= p && misplaced <= p - exact && !(exact == p - 1 && misplaced == 1),
            "response out of range: " + text);
    return exact * (p + 1) + misplaced;
}

int feedback(const Code& guess, const Code& secret, unsigned guessMask, unsigned secretMask) {
    int exact = 0;
    for (int i = 0; i < p; ++i) exact += guess[i] == secret[i];
    const int common = __builtin_popcount(guessMask & secretMask);
    return exact * (p + 1) + (common - exact);
}

unsigned symbolMask(const Code& code) {
    unsigned mask = 0;
    for (const int symbol : code) mask |= 1u << symbol;
    return mask;
}

struct Game {
    int c;
    std::vector<Code> codes;
    State all;
    std::vector<int> ranks;
    std::vector<unsigned> masks;
    std::vector<std::uint8_t> table;

    explicit Game(int symbols) : c(symbols) {
        require(c >= p && c <= 10, "supported games are AB(5,c), 5 <= c <= 10");
        int count = 1;
        int addressSpace = 1;
        for (int i = 0; i < p; ++i) {
            count *= c - i;
            addressSpace *= c;
        }
        ranks.assign(addressSpace, -1);
        Code code{};
        enumerate(code, 0, 0);
        require(static_cast<int>(codes.size()) == count, "falling factorial count mismatch");
        all.resize(count);
        std::iota(all.begin(), all.end(), 0);
    }

    int key(const Code& code) const {
        int result = 0;
        for (const int symbol : code) result = result * c + symbol;
        return result;
    }

    void enumerate(Code& code, int position, unsigned used) {
        if (position == p) {
            const int index = key(code);
            require(ranks[index] == -1, "duplicate code in enumeration");
            ranks[index] = static_cast<int>(codes.size());
            codes.push_back(code);
            masks.push_back(used);
            return;
        }
        for (int symbol = 0; symbol < c; ++symbol) {
            const unsigned bit = 1u << symbol;
            if (used & bit) continue;
            code[position] = symbol;
            enumerate(code, position + 1, used | bit);
        }
    }

    int parseCode(const std::string& token) const {
        std::vector<int> symbols;
        if (token.find(',') == std::string::npos) {
            for (const char ch : token) {
                if (ch >= '1' && ch <= '9') {
                    symbols.push_back(ch - '0');
                } else if (ch >= 'A' && ch <= 'Z') {
                    symbols.push_back(10 + (ch - 'A'));
                } else {
                    throw std::runtime_error(std::string("invalid symbol character: ") + ch);
                }
            }
        } else {
            std::istringstream stream(token);
            require(token.back() != ',', "trailing comma in guess");
            for (std::string symbol; std::getline(stream, symbol, ',');)
                symbols.push_back(number(symbol));
        }
        require(symbols.size() == p, "wrong guess length: " + token);
        Code code{};
        for (int i = 0; i < p; ++i) {
            require(symbols[i] >= 1 && symbols[i] <= c, "symbol out of range: " + token);
            code[i] = symbols[i] - 1;
        }
        require(__builtin_popcount(symbolMask(code)) == p, "repeated symbol: " + token);
        return ranks.at(key(code));
    }

    int score(int guess, int secret) const {
        return feedback(codes[guess], codes[secret], masks[guess], masks[secret]);
    }

    const std::uint8_t* row(int guess) const {
        return table.data() + std::size_t(guess) * codes.size();
    }

    void buildTable() {
        const int n = static_cast<int>(codes.size());
        table.resize(std::size_t(n) * n);
        #pragma omp parallel for schedule(static)
        for (int g = 0; g < n; ++g) {
            auto* output = table.data() + std::size_t(g) * n;
            for (int s = 0; s < n; ++s) output[s] = score(g, s);
        }
    }

    State bucket(const State& state, int guess, int reply) const {
        State result;
        const auto* outcomes = row(guess);
        for (int s : state) {
            if (outcomes[s] == reply) result.push_back(s);
        }
        return result;
    }

    std::array<State, responses> partition(const State& state, int guess) const {
        std::array<State, responses> result;
        const auto* outcomes = row(guess);
        for (int s : state) result[outcomes[s]].push_back(s);
        return result;
    }
};

std::ifstream input(const std::string& filename) {
    std::ifstream stream(filename);
    require(stream.is_open(), "cannot open " + filename);
    return stream;
}

struct Node {
    int guess;
    std::map<int, int> edges;
};

int checkUpper(const Game& game, const std::string& filename, int depth) {
    auto stream = input(filename);
    std::map<int, Node> nodes;
    int root = -1;
    for (std::string line; std::getline(stream, line);) {
        const auto tokens = words(line);
        if (tokens.empty() || tokens[0].front() == '#') continue;
        require(tokens.size() >= 4, "truncated tree node");
        const int id = number(tokens[0]);
        (void)number(tokens[1]); // Untrusted annotated depth.
        Node node{game.parseCode(tokens[2]), {}};
        require(tokens.size() - 4 == std::size_t(number(tokens[3])), "wrong edge count");
        for (std::size_t i = 4; i < tokens.size(); ++i) {
            const auto colon = tokens[i].find(':');
            require(colon != std::string::npos, "missing edge separator");
            const int reply = response(tokens[i].substr(0, colon));
            require(reply != win, "win cannot have an outgoing edge");
            require(node.edges.emplace(reply, number(tokens[i].substr(colon + 1))).second,
                    "duplicate feedback edge");
        }
        require(nodes.emplace(id, std::move(node)).second, "duplicate tree node");
        if (root == -1) root = id;
    }
    require(stream.eof(), "tree read error");
    require(root >= 0, "empty tree");
    for (const auto& [id, node] : nodes) {
        for (const auto& [reply, child] : node.edges)
            require(nodes.find(child) != nodes.end(), "unknown edge destination");
    }

    std::map<int, int> histogram;
    std::set<int> visited;
    std::set<std::pair<int, int>> usedEdges;
    for (const int secret : game.all) {
        int id = root;
        int successes = 0;
        for (int turn = 1; turn <= depth; ++turn) {
            visited.insert(id);
            const Node& node = nodes.at(id);
            const int reply = game.score(node.guess, secret);
            if (node.guess == secret) {
                require(reply == win, "inconsistent successful feedback");
                ++histogram[turn];
                successes = 1;
                break;
            }
            require(reply != win, "winning feedback on unequal codes");
            if (turn == depth) break;
            require(node.edges.find(reply) != node.edges.end(),
                    "missing branch, node " + std::to_string(id) +
                    ", secret rank " + std::to_string(secret));
            usedEdges.emplace(id, reply);
            id = node.edges.at(reply);
        }
        require(successes == 1, "depth exhausted for secret rank " + std::to_string(secret));
    }
    require(visited.size() == nodes.size(), "unreachable tree nodes");
    for (const auto& [id, node] : nodes) {
        for (const auto& [reply, child] : node.edges)
            require(usedEdges.count({id, reply}) != 0, "edge never justified by a legal secret");
    }
    std::cout << "UPPER VERIFIED - " << game.codes.size() << " secrets, " << nodes.size()
              << " nodes, worst case " << histogram.rbegin()->first << '\n';
    for (const auto& [turn, count] : histogram) std::cout << turn << " guesses: " << count << '\n';
    return histogram.rbegin()->first;
}

struct RefutationRow {
    int reply;
    int child;
};

using Refutation = std::map<int, std::map<int, RefutationRow>>;

void verifyRefutationState(const Game& game, const Refutation& proof, const State& state,
                           int node, int depth) {
    require(!state.empty(), "empty refutation bucket at node " + std::to_string(node));
    if (depth == 0) return;
    const auto found = proof.find(node);
    require(found != proof.end() && found->second.size() == game.all.size(),
            "missing legal guess witnesses at node " + std::to_string(node));
    for (const auto& [guess, witness] : found->second) {
        State next;
        for (int secret : state) {
            if (game.score(guess, secret) == witness.reply) next.push_back(secret);
        }
        verifyRefutationState(game, proof, next, witness.child, depth - 1);
    }
}

void checkExplicitRefutation(const Game& game, const std::string& filename, int depth) {
    require(static_cast<std::size_t>(depth) < game.all.size(), "budget already guarantees a win");
    auto stream = input(filename);
    Refutation proof;
    for (std::string line; std::getline(stream, line);) {
        const auto tokens = words(line);
        if (tokens.empty() || tokens[0].front() == '#') continue;
        require(tokens.size() == 4, "expected node, guess, reply, and child");
        const int node = number(tokens[0]);
        const int guess = game.parseCode(tokens[1]);
        const int reply = response(tokens[2]);
        const int child = number(tokens[3]);
        require(reply != win, "refutation reply must be nonwinning");
        require(proof[node].emplace(guess, RefutationRow{reply, child}).second,
                "duplicate guess in refutation node");
    }
    require(stream.eof(), "refutation read error");
    verifyRefutationState(game, proof, game.all, 0, depth);
    std::cout << "LOWER VERIFIED - budget " << depth << " is impossible\n";
}

struct Action {
    Code positions; // output i reads input positions[i]
    std::array<int, 10> symbols;
};

int transform(const Game& game, const Action& action, int index) {
    Code output{};
    for (int i = 0; i < p; ++i)
        output[i] = action.symbols[game.codes[index][action.positions[i]]];
    return game.ranks[game.key(output)];
}

// Every action is a pair of bijections. The chosen symbol permutation on
// 0..p-1 is inverse to the position permutation, so it fixes the first code.
std::vector<Action> firstStabilizer(const Game& game) {
    std::vector<Action> group;
    Action action;
    std::iota(action.positions.begin(), action.positions.end(), 0);
    std::iota(action.symbols.begin(), action.symbols.end(), 0);
    do {
        for (int i = 0; i < p; ++i) action.symbols[action.positions[i]] = i;
        do {
            group.push_back(action);
        } while (std::next_permutation(action.symbols.begin() + p, action.symbols.begin() + game.c));
    } while (std::next_permutation(action.positions.begin(), action.positions.end()));
    return group;
}

void cover(const Game& game, const std::vector<Action>& group, int guess,
           std::vector<bool>& covered) {
    for (const auto& action : group) covered[transform(game, action, guess)] = true;
}

State representatives(const Game& game, const std::vector<Action>& group) {
    State result;
    std::vector<bool> covered(game.all.size());
    for (int guess : game.all) {
        if (covered[guess]) continue;
        result.push_back(guess);
        cover(game, group, guess, covered);
    }
    return result;
}

int maxDistinct(const Game& game, const State& state, int bound) {
    if (state.empty()) return 0;
    const int ceiling = std::min(bound, static_cast<int>(state.size()));
    int best = 1;
    for (int guess : game.all) {
        if (best == ceiling) break;
        const auto* outcomes = game.row(guess);
        std::uint64_t seen = 0;
        for (int s : state) seen |= std::uint64_t{1} << outcomes[s];
        best = std::max(best, __builtin_popcountll(seen));
    }
    return best;
}

struct Capacity {
    Counts two{};
    Counts three{};
    int four = 1;
};

Capacity capacities(const Game& game, const State& reps) {
    const auto rootCells = game.partition(game.all, 0);
    Capacity capacity;
    int reachable = 0;
    for (const auto& cell : rootCells) reachable += !cell.empty();
    for (int r = 0; r < responses; ++r)
        capacity.two[r] = maxDistinct(game, rootCells[r], reachable);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < responses; ++r) {
        if (r == win || rootCells[r].empty()) continue;
        for (int guess : reps) {
            auto cells = game.partition(rootCells[r], guess);
            int total = static_cast<int>(cells[win].size());
            for (int q = 0; q < responses; ++q) {
                if (q == win) continue;
                total += maxDistinct(game, cells[q], std::min(capacity.two[r], capacity.two[q]));
            }
            capacity.three[r] = std::max(capacity.three[r], total);
        }
    }
    for (int count : capacity.three) capacity.four += count;
    std::cout << "Recomputed |feedback| = " << reachable << ", capacity(4) = "
              << capacity.four << '\n';
    return capacity;
}

bool separates(const Game& game, const State& state) {
    if (state.size() <= 1) return true;
    for (int guess : game.all) {
        const auto* outcomes = game.row(guess);
        std::uint64_t seen = 0;
        bool collision = false;
        for (int s : state) {
            const auto bit = std::uint64_t{1} << outcomes[s];
            if (seen & bit) {
                collision = true;
                break;
            }
            seen |= bit;
        }
        if (!collision) return true;
    }
    return false;
}

bool impossibleInThree(const Game& game, const State& state, const Counts& capTwo) {
    if (state.size() <= 1) return false;
    // Every guess needs a nonwinning bucket which cannot be solved in two.
    for (int guess : game.all) {
        const auto* outcomes = game.row(guess);
        Counts counts{};
        bool overflow = false;
        for (int s : state) {
            const auto r = outcomes[s];
            if (++counts[r] > capTwo[r]) {
                overflow = true;
                break;
            }
        }
        if (overflow) continue; // capTwo[win] = 1, unreachable for the winning bucket.
        const auto cells = game.partition(state, guess);
        bool hasLosingReply = false;
        for (int r = 0; r < responses; ++r) {
            if (r != win && !separates(game, cells[r])) {
                hasLosingReply = true;
                break;
            }
        }
        if (!hasLosingReply) return false;
    }
    return true;
}

struct Witness {
    int guess;
    int reply;
    char kind; // 'S' (capacity), 'N' (no-split), 'D' (exhaustive endgame)
};

struct Block {
    int guess;
    int reply;
    std::vector<Witness> witnesses;
};

std::vector<Block> parseLower(const Game& game, const std::string& filename) {
    auto stream = input(filename);
    std::vector<Block> blocks;
    bool open = false;
    for (std::string line; std::getline(stream, line);) {
        const auto tokens = words(line);
        if (tokens.empty() || tokens[0].front() == '#') continue;
        if (tokens[0] == "G2") {
            require(!open && tokens.size() == 8 && tokens[4] == "BUCKET" && tokens[6] == "SIZE",
                    "invalid G2 record");
            const int reply = response(tokens[5]);
            require(reply != win, "G2 witness must be nonwinning");
            blocks.push_back({game.parseCode(tokens[1]), reply, {}});
            open = true;
        } else if (tokens[0] == "END") {
            require(open && tokens.size() == 4, "invalid END record");
            require(game.parseCode(tokens[1]) == blocks.back().guess &&
                    response(tokens[2]) == blocks.back().reply, "END does not match G2");
            if (tokens[3] != "REFUTED") blocks.pop_back();
            open = false;
        } else {
            require(open && tokens.size() == 3 &&
                    (tokens[2] == "S" || tokens[2] == "N" || tokens[2] == "D"),
                    "invalid G3 witness");
            const int reply = response(tokens[1]);
            require(reply != win, "G3 witness must be nonwinning");
            blocks.back().witnesses.push_back({game.parseCode(tokens[0]), reply, tokens[2][0]});
        }
    }
    require(!open && stream.eof(), "incomplete refutation");
    return blocks;
}

void checkLower(Game& game, const std::string& filename, int firstReply, int remaining) {
    require(remaining == 4 || remaining == 5, "supported remaining depths are 4 or 5");
    require(firstReply != win, "first witness must be nonwinning");
    const auto blocks = parseLower(game, filename);
    game.buildTable();
    const auto group = firstStabilizer(game);
    const auto reps = representatives(game, group);
    const auto cap = capacities(game, reps);
    const State first = game.bucket(game.all, 0, firstReply);
    require(!first.empty(), "first witness has no compatible secret");
    std::cout << "First bucket = " << first.size() << ", second-guess orbits = " << reps.size()
              << ", remaining = " << remaining << std::endl;

    std::vector<bool> covered2(game.all.size());
    int sizeWitnesses = 0;
    int noSplitWitnesses = 0;
    int deepWitnesses = 0;
    for (const auto& block : blocks) {
        require(!covered2[block.guess], "duplicate second-guess orbit");
        const State second = game.bucket(first, block.guess, block.reply);
        require(!second.empty(), "second-guess bucket is empty");
        std::vector<Action> stabilizer;
        for (const auto& action : group) {
            if (transform(game, action, block.guess) == block.guess) stabilizer.push_back(action);
        }

        std::vector<bool> covered3(game.all.size());
        std::vector<State> deepChecks;
        for (const auto& [guess, reply, kind] : block.witnesses) {
            require(!covered3[guess], "duplicate third-guess orbit");
            cover(game, stabilizer, guess, covered3);
            State third = game.bucket(second, guess, reply);
            if (kind == 'S') {
                const int capLimit = (remaining == 5) ? cap.three[reply] : cap.two[reply];
                require(static_cast<int>(third.size()) > capLimit,
                        "third-guess bucket does not exceed its recomputed capacity");
                ++sizeWitnesses;
            } else if (kind == 'N') {
                require(reply != win && third.size() == second.size(),
                        "N witness must not split the second-guess bucket");
                ++noSplitWitnesses;
            } else {
                deepChecks.push_back(std::move(third));
            }
        }
        require(std::all_of(covered3.begin(), covered3.end(), [](bool seen) { return seen; }),
                "uncovered third guess");
        int failures = 0;
        #pragma omp parallel for schedule(dynamic, 8) reduction(+:failures)
        for (int i = 0; i < static_cast<int>(deepChecks.size()); ++i) {
            if (remaining == 5) {
                failures += !impossibleInThree(game, deepChecks[i], cap.two);
            } else {
                failures += separates(game, deepChecks[i]);
            }
        }
        require(failures == 0,
                remaining == 5
                    ? "a purported losing third-guess bucket can be solved in three"
                    : "a purported losing third-guess bucket can be solved in two");
        deepWitnesses += static_cast<int>(deepChecks.size());
        cover(game, group, block.guess, covered2);
        std::cout << "Checked second guess rank " << block.guess
                  << " (" << deepChecks.size() << " endgame checks)" << std::endl;
    }
    int omitted = 0;
    for (int guess : reps) {
        if (covered2[guess]) continue;
        const auto cells = game.partition(first, guess);
        bool justified = false;
        for (int r = 0; r < responses; ++r) {
            if (r == win) continue;
            const int capLimit = (remaining == 5) ? cap.four : cap.three[r];
            if (static_cast<int>(cells[r].size()) > capLimit ||
                cells[r].size() == first.size()) {
                justified = true;
                break;
            }
        }
        require(justified, "uncovered second guess rank " + std::to_string(guess));
        cover(game, group, guess, covered2);
        ++omitted;
    }
    require(std::all_of(covered2.begin(), covered2.end(), [](bool seen) { return seen; }), "uncovered second guess");
    std::cout << "LOWER VERIFIED - " << (remaining + 1) << " guesses impossible (remaining="
              << remaining << "), " << omitted
              << " omitted second-guess orbits, " << sizeWitnesses
              << " capacity witnesses, " << noSplitWitnesses
              << " no-split witnesses, " << deepWitnesses << " endgame witnesses\n";
}

} // namespace

int main(int argc, char** argv) {
    try {
        require(argc >= 3,
                "usage: abverify count C | upper C TREE DEPTH | lower C REFUTATION FIRST_REPLY [REMAINING] | refute C TABLE DEPTH");
        const std::string mode = argv[1];
        Game game(number(argv[2]));
        if (mode == "count" && argc == 3) {
            std::cout << "P(" << game.c << ",5) = " << game.codes.size() << '\n';
        } else if (mode == "upper" && argc == 5) {
            checkUpper(game, argv[3], number(argv[4]));
        } else if (mode == "lower" && (argc == 5 || argc == 6)) {
            const int remaining = (argc == 6) ? number(argv[5]) : 5;
            checkLower(game, argv[3], response(argv[4]), remaining);
        } else if (mode == "refute" && argc == 5) {
            checkExplicitRefutation(game, argv[3], number(argv[4]));
        } else {
            throw std::runtime_error("invalid arguments");
        }
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "REJECTED: " << error.what() << '\n';
        return 1;
    }
}
