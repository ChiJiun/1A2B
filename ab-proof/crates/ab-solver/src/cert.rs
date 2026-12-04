use ab_core::{Game, Perm, Sha256};
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::Arc;

/// Upper-bound strategy tree node.
#[derive(Clone, Debug)]
pub struct StrategyNode {
    pub guess: u32,
    /// Non-terminal feedback index -> child strategy node.
    pub children: Vec<(usize, StrategyNode)>,
}

impl StrategyNode {
    pub fn leaf(guess: u32) -> Self {
        Self {
            guess,
            children: Vec::new(),
        }
    }

    /// Transport this strategy tree by an isomorphism `tau in S_c x S_p`.
    /// Feedbacks are invariant under `tau`, so only guesses are mapped.
    pub fn map_perm(&self, game: &Game, tau: &Perm) -> Self {
        let new_guess = tau.apply_id(game, self.guess);
        let new_children = self
            .children
            .iter()
            .map(|(fb, ch)| (*fb, ch.map_perm(game, tau)))
            .collect();
        Self {
            guess: new_guess,
            children: new_children,
        }
    }

    #[allow(dead_code)]
    pub fn node_count(&self) -> usize {
        1 + self.children.iter().map(|(_, c)| c.node_count()).sum::<usize>()
    }

    #[allow(dead_code)]
    pub fn max_depth(&self) -> usize {
        if self.children.is_empty() {
            1
        } else {
            1 + self
                .children
                .iter()
                .map(|(_, c)| c.max_depth())
                .max()
                .unwrap_or(0)
        }
    }
}

/// Write a machine-readable upper-bound strategy certificate and return `(num_nodes, sha256_hex)`.
pub fn write_strategy_cert(
    game: &Game,
    depth: usize,
    root: &StrategyNode,
    path: &Path,
) -> std::io::Result<(usize, String)> {
    // Flatten tree in pre-order (root = 0)
    struct FlatNode {
        guess: u32,
        children: Vec<(usize, usize)>,
    }

    fn flatten(node: &StrategyNode, out: &mut Vec<FlatNode>) -> usize {
        let id = out.len();
        out.push(FlatNode {
            guess: node.guess,
            children: Vec::new(),
        });
        let mut child_ids = Vec::with_capacity(node.children.len());
        for (fb, ch) in &node.children {
            let cid = flatten(ch, out);
            child_ids.push((*fb, cid));
        }
        out[id].children = child_ids;
        id
    }

    let mut flat = Vec::new();
    flatten(root, &mut flat);

    let mut buf = Vec::with_capacity(flat.len() * 48);
    writeln!(&mut buf, "AB_STRATEGY_CERT v1")?;
    writeln!(&mut buf, "P {}", game.p)?;
    writeln!(&mut buf, "C {}", game.c)?;
    writeln!(&mut buf, "DEPTH {}", depth)?;
    writeln!(&mut buf, "NODES {}", flat.len())?;

    for (id, node) in flat.iter().enumerate() {
        write!(
            &mut buf,
            "{} {} {}",
            id,
            game.format_code(node.guess),
            node.children.len()
        )?;
        for &(fb_idx, cid) in &node.children {
            write!(&mut buf, " {}:{}", game.feedbacks[fb_idx], cid)?;
        }
        writeln!(&mut buf)?;
    }
    writeln!(&mut buf, "END")?;

    let checksum = Sha256::hex_digest(&buf);
    let file = File::create(path)?;
    let mut writer = BufWriter::new(file);
    writer.write_all(&buf)?;
    writer.flush()?;

    Ok((flat.len(), checksum))
}

/// In-memory refutation proof node proving `solve(S(H), depth) == Impossible`.
#[derive(Clone, Debug)]
pub enum RefuteNode {
    BaseZero,
    BaseOne,
    BaseTwo,
    BaseThree,
    CapBound,
    Branch {
        depth: usize,
        /// `(guess_rep, non_terminal_fb_idx, child_refutation)` covering all legal guesses under `Stab(H)`.
        entries: Vec<(u32, usize, Arc<RefuteNode>)>,
    },
    /// Transported proof: `tau` maps current candidate set `S` into `target`'s candidate set.
    Transport {
        depth: usize,
        tau: Perm,
        target: Arc<RefuteNode>,
    },
}

impl RefuteNode {
    pub fn map_perm(&self, game: &Game, tau: &Perm) -> RefuteNode {
        match self {
            RefuteNode::BaseZero => RefuteNode::BaseZero,
            RefuteNode::BaseOne => RefuteNode::BaseOne,
            RefuteNode::BaseTwo => RefuteNode::BaseTwo,
            RefuteNode::BaseThree => RefuteNode::BaseThree,
            RefuteNode::CapBound => RefuteNode::CapBound,
            RefuteNode::Branch { depth, entries } => {
                let mapped = entries
                    .iter()
                    .map(|(g, fb, ch)| {
                        let ng = tau.apply_id(game, *g);
                        (ng, *fb, Arc::new(ch.map_perm(game, tau)))
                    })
                    .collect();
                RefuteNode::Branch {
                    depth: *depth,
                    entries: mapped,
                }
            }
            RefuteNode::Transport {
                depth,
                tau: inner_tau,
                target,
            } => {
                // If `inner_tau` maps `S_old` to `S_target`, and `tau` maps `S_old` to `S_new`,
                // then `inner_tau ∘ tau^{-1}` maps `S_new` to `S_target`.
                RefuteNode::Transport {
                    depth: *depth,
                    tau: inner_tau.compose(&tau.inverse()),
                    target: Arc::clone(target),
                }
            }
        }
    }
}

/// Serialize a refutation proof rooted at `root` (with full candidate set `0..N-1` at `depth`)
/// into topological DAG format (`*.refute.cert`), emitting `ISO` references ONLY to already-emitted
/// primary nodes in exact verifier traversal order.
pub fn write_refute_cert(
    game: &Game,
    depth: usize,
    root: &RefuteNode,
    path: &Path,
) -> std::io::Result<(usize, String)> {
    let mut lines: Vec<String> = Vec::new();
    // Deduplicate stateless leaf nodes `(depth, rule_tag)` so certificates stay compact.
    let mut leaf_ids: HashMap<(usize, &'static str), usize> = HashMap::new();
    // Map (canonical_ids, depth) -> (emitted_node_id, perm_to_canon)
    // Only populated for non-trivial nodes (Branch) that are ACTUALLY emitted in the final proof.
    let mut emitted_canon: HashMap<(Vec<u32>, usize), (usize, Perm)> = HashMap::new();

    fn emit_leaf(
        depth: usize,
        tag: &'static str,
        lines: &mut Vec<String>,
        leaf_ids: &mut HashMap<(usize, &'static str), usize>,
    ) -> usize {
        if let Some(&id) = leaf_ids.get(&(depth, tag)) {
            return id;
        }
        let id = lines.len();
        lines.push(format!("{} {} {}", id, depth, tag));
        leaf_ids.insert((depth, tag), id);
        id
    }

    fn emit_node(
        game: &Game,
        node: &RefuteNode,
        cands: &[u32],
        depth: usize,
        lines: &mut Vec<String>,
        leaf_ids: &mut HashMap<(usize, &'static str), usize>,
        emitted_canon: &mut HashMap<(Vec<u32>, usize), (usize, Perm)>,
    ) -> usize {
        match node {
            RefuteNode::BaseZero => emit_leaf(depth, "BASE0", lines, leaf_ids),
            RefuteNode::BaseOne => emit_leaf(depth, "BASE1", lines, leaf_ids),
            RefuteNode::BaseTwo => emit_leaf(depth, "BASE2", lines, leaf_ids),
            RefuteNode::BaseThree => emit_leaf(depth, "BASE3", lines, leaf_ids),
            RefuteNode::CapBound => emit_leaf(depth, "CAP", lines, leaf_ids),
            RefuteNode::Transport { tau, target, .. } => {
                if cands.len() <= 128 {
                    let (canon, p_cur) = ab_core::canonicalize_candidate_set(game, cands);
                    if let Some((target_id, p_tgt)) = emitted_canon.get(&(canon, depth)) {
                        let iso = p_tgt.inverse().compose(&p_cur);
                        let id = lines.len();
                        lines.push(format!(
                            "{} {} ISO {} {} {}",
                            id,
                            depth,
                            target_id,
                            fmt_u8_csv(&iso.sigma),
                            fmt_u8_csv(&iso.rho)
                        ));
                        return id;
                    }
                }
                let expanded = target.map_perm(game, &tau.inverse());
                emit_node(game, &expanded, cands, depth, lines, leaf_ids, emitted_canon)
            }
            RefuteNode::Branch { entries, .. } => {
                let canon_info = if cands.len() <= 128 {
                    let (canon, p_cur) = ab_core::canonicalize_candidate_set(game, cands);
                    if let Some((target_id, p_tgt)) = emitted_canon.get(&(canon.clone(), depth)) {
                        let iso = p_tgt.inverse().compose(&p_cur);
                        let id = lines.len();
                        lines.push(format!(
                            "{} {} ISO {} {} {}",
                            id,
                            depth,
                            target_id,
                            fmt_u8_csv(&iso.sigma),
                            fmt_u8_csv(&iso.rho)
                        ));
                        return id;
                    }
                    Some((canon, p_cur))
                } else {
                    None
                };

                let mut child_refs = Vec::with_capacity(entries.len());
                for (g, fb_idx, ch) in entries {
                    let child_cands = game.filter_candidates(*g, *fb_idx, cands);
                    let cid = emit_node(
                        game,
                        ch,
                        &child_cands,
                        depth - 1,
                        lines,
                        leaf_ids,
                        emitted_canon,
                    );
                    child_refs.push((*g, *fb_idx, cid));
                }

                let id = lines.len();
                let mut line = format!("{} {} BRANCH {}", id, depth, child_refs.len());
                for (g, fb_idx, cid) in child_refs {
                    line.push(' ');
                    line.push_str(&game.format_code(g));
                    line.push('@');
                    line.push_str(&game.feedbacks[fb_idx].to_string());
                    line.push_str("->");
                    line.push_str(&cid.to_string());
                }
                lines.push(line);

                if let Some((canon, p_cur)) = canon_info {
                    emitted_canon.insert((canon, depth), (id, p_cur));
                }
                id
            }
        }
    }

    let all_ids: Vec<u32> = (0..game.num_codes as u32).collect();
    let root_id = emit_node(
        game,
        root,
        &all_ids,
        depth,
        &mut lines,
        &mut leaf_ids,
        &mut emitted_canon,
    );

    let mut buf = Vec::with_capacity(lines.len() * 64);
    writeln!(&mut buf, "AB_REFUTE_CERT v1")?;
    writeln!(&mut buf, "P {}", game.p)?;
    writeln!(&mut buf, "C {}", game.c)?;
    writeln!(&mut buf, "DEPTH {}", depth)?;
    writeln!(&mut buf, "ROOT {}", root_id)?;
    writeln!(&mut buf, "NODES {}", lines.len())?;
    for l in &lines {
        writeln!(&mut buf, "{}", l)?;
    }
    writeln!(&mut buf, "END")?;

    let checksum = Sha256::hex_digest(&buf);
    let file = File::create(path)?;
    let mut writer = BufWriter::new(file);
    writer.write_all(&buf)?;
    writer.flush()?;

    Ok((lines.len(), checksum))
}

fn fmt_u8_csv(xs: &[u8]) -> String {
    let mut s = String::with_capacity(xs.len() * 2);
    for (i, &v) in xs.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&v.to_string());
    }
    s
}
