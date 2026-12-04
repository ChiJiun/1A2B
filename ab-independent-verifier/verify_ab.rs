//! verify_ab.rs
//! ============
//! Standalone, zero-dependency, `#![forbid(unsafe_code)]` Rust certificate verifier
//! for Generalized AB(p, c) without repetition.
//!
//! Compile directly with:
//!   rustc -O -C target-cpu=native verify_ab.rs -o verify_ab.exe
//!
//! Accepts the exact same JSON certificate schema as `verify_ab.py`, while verifying
//! large AB(5, 9) and AB(5, 10) upper/lower certificates in milliseconds.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs;
use std::process;

type Code = Vec<u8>;
type Score = (u8, u8);

// ============================================================================
// 1. Minimal Self-Contained JSON Parser (Zero External Crates in TCB)
// ============================================================================

#[derive(Clone, Debug)]
enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    fn as_obj(&self, ctx: &str) -> Result<&BTreeMap<String, Json>, String> {
        match self {
            Json::Obj(m) => Ok(m),
            _ => Err(format!("{ctx}: expected JSON object")),
        }
    }
    fn as_arr(&self, ctx: &str) -> Result<&Vec<Json>, String> {
        match self {
            Json::Arr(a) => Ok(a),
            _ => Err(format!("{ctx}: expected JSON array")),
        }
    }
    fn as_usize(&self, ctx: &str) -> Result<usize, String> {
        match self {
            Json::Int(n) if *n >= 0 => Ok(*n as usize),
            _ => Err(format!("{ctx}: expected non-negative integer, got {self:?}")),
        }
    }
    fn as_bool(&self, ctx: &str) -> Result<bool, String> {
        match self {
            Json::Bool(b) => Ok(*b),
            _ => Err(format!("{ctx}: expected boolean")),
        }
    }
    fn as_str(&self, ctx: &str) -> Result<&str, String> {
        match self {
            Json::Str(s) => Ok(s.as_str()),
            _ => Err(format!("{ctx}: expected string")),
        }
    }
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.src.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        match self.peek().ok_or_else(|| "Unexpected EOF in JSON".to_string())? {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => self.parse_str().map(Json::Str),
            b't' => self.expect_kw(b"true", Json::Bool(true)),
            b'f' => self.expect_kw(b"false", Json::Bool(false)),
            b'n' => self.expect_kw(b"null", Json::Null),
            c if c == b'-' || c.is_ascii_digit() => self.parse_int(),
            c => Err(format!("Unexpected byte '{}' at pos {}", c as char, self.pos)),
        }
    }

    fn expect_kw(&mut self, kw: &[u8], val: Json) -> Result<Json, String> {
        self.skip_ws();
        if self.src.get(self.pos..self.pos + kw.len()) == Some(kw) {
            self.pos += kw.len();
            Ok(val)
        } else {
            Err(format!("Invalid keyword at pos {}", self.pos))
        }
    }

    fn parse_int(&mut self) -> Result<Json, String> {
        self.skip_ws();
        let start = self.pos;
        if self.src.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.src[start..self.pos]).map_err(|e| e.to_string())?;
        let v: i64 = s.parse().map_err(|e| format!("Invalid integer '{s}': {e}"))?;
        Ok(Json::Int(v))
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.src.get(self.pos) != Some(&b'"') {
            return Err(format!("Expected '\"' at pos {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.src.get(self.pos).ok_or("EOF in string escape")?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        _ => return Err(format!("Unsupported escape \\{}", esc as char)),
                    }
                }
                _ => out.push(b as char),
            }
        }
        Err("Unterminated string".to_string())
    }

    fn parse_arr(&mut self) -> Result<Json, String> {
        self.skip_ws();
        self.pos += 1; // '['
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Arr(items));
                }
                _ => return Err(format!("Expected ',' or ']' at pos {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<Json, String> {
        self.skip_ws();
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Obj(map));
        }
        loop {
            let key = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("Expected ':' after key '{key}' at pos {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Obj(map));
                }
                _ => return Err(format!("Expected ',' or '}}' at pos {}", self.pos)),
            }
        }
    }
}

fn parse_json(text: &str) -> Result<Json, String> {
    let mut p = JsonParser { src: text.as_bytes(), pos: 0 };
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.src.len() {
        return Err(format!("Trailing characters at pos {}", p.pos));
    }
    Ok(val)
}

// ============================================================================
// 2. Independent Game Primitives: Distinct Codes, Enumeration, Feedback
// ============================================================================

fn expected_secret_count(p: usize, c: usize) -> Result<usize, String> {
    if p > c || c > 36 {
        return Err(format!("Invalid parameters p={p}, c={c} (require p <= c <= 36)"));
    }
    let mut prod = 1usize;
    for i in 0..p {
        prod = prod.checked_mul(c - i).ok_or("Overflow in P(c,p)")?;
    }
    Ok(prod)
}

fn parse_code(raw: &Json, p: usize, c: usize, ctx: &str) -> Result<Code, String> {
    let syms: Vec<u8> = match raw {
        Json::Str(s) => {
            let mut v = Vec::with_capacity(s.len());
            for ch in s.trim().chars() {
                let d = ch.to_digit(36).ok_or_else(|| format!("{ctx}: bad char '{ch}'"))? as usize;
                if d >= c {
                    return Err(format!("{ctx}: symbol {d} >= c={c}"));
                }
                v.push(d as u8);
            }
            v
        }
        Json::Arr(arr) => {
            let mut v = Vec::with_capacity(arr.len());
            for (i, item) in arr.iter().enumerate() {
                let d = item.as_usize(&format!("{ctx}[{i}]"))?;
                if d >= c {
                    return Err(format!("{ctx}[{i}]: symbol {d} >= c={c}"));
                }
                v.push(d as u8);
            }
            v
        }
        _ => return Err(format!("{ctx}: expected array or string")),
    };

    if syms.len() != p {
        return Err(format!("{ctx}: expected length p={p}, got {}", syms.len()));
    }
    for i in 0..p {
        for j in (i + 1)..p {
            if syms[i] == syms[j] {
                return Err(format!("{ctx}: duplicate symbol {} at {i} and {j}", syms[i]));
            }
        }
    }
    Ok(syms)
}

fn enumerate_codes(p: usize, c: usize) -> Result<Vec<Code>, String> {
    let exp = expected_secret_count(p, c)?;
    let mut out = Vec::with_capacity(exp);
    let mut used = vec![false; c];
    let mut cur = Vec::with_capacity(p);

    fn dfs(p: usize, c: usize, used: &mut [bool], cur: &mut Vec<u8>, out: &mut Vec<Code>) {
        if cur.len() == p {
            out.push(cur.clone());
            return;
        }
        for sym in 0..c {
            if !used[sym] {
                used[sym] = true;
                cur.push(sym as u8);
                dfs(p, c, used, cur, out);
                cur.pop();
                used[sym] = false;
            }
        }
    }

    dfs(p, c, &mut used, &mut cur, &mut out);
    if out.len() != exp {
        return Err(format!("Enumeration count {} != P({c},{p})={exp}", out.len()));
    }
    let uniq: HashSet<&Code> = out.iter().collect();
    if uniq.len() != exp {
        return Err("Duplicate secret generated during enumeration".to_string());
    }
    Ok(out)
}

#[inline]
fn feedback(g: &[u8], s: &[u8]) -> Score {
    let p = g.len();
    let mut a = 0u8;
    let mut s_mask = 0u64;
    for i in 0..p {
        if g[i] == s[i] {
            a += 1;
        }
        s_mask |= 1u64 << s[i];
    }
    let mut common = 0u8;
    for &gi in g {
        if (s_mask >> gi) & 1 != 0 {
            common += 1;
        }
    }
    (a, common - a)
}

fn parse_score(raw: &Json, p: usize, ctx: &str) -> Result<Score, String> {
    match raw {
        Json::Str(s) => {
            let up = s.trim().to_ascii_uppercase();
            let rest = up.strip_suffix('B').ok_or_else(|| format!("{ctx}: bad score '{s}'"))?;
            let (a_s, b_s) = rest.split_once('A').ok_or_else(|| format!("{ctx}: bad score '{s}'"))?;
            let a: usize = a_s.parse().map_err(|_| format!("{ctx}: bad A in '{s}'"))?;
            let b: usize = b_s.parse().map_err(|_| format!("{ctx}: bad B in '{s}'"))?;
            if a <= p && b <= p && a + b <= p {
                Ok((a as u8, b as u8))
            } else {
                Err(format!("{ctx}: score ({a},{b}) out of range for p={p}"))
            }
        }
        Json::Arr(arr) if arr.len() == 2 => {
            let a = arr[0].as_usize(&format!("{ctx}.A"))?;
            let b = arr[1].as_usize(&format!("{ctx}.B"))?;
            if a <= p && b <= p && a + b <= p {
                Ok((a as u8, b as u8))
            } else {
                Err(format!("{ctx}: score ({a},{b}) out of range for p={p}"))
            }
        }
        _ => Err(format!("{ctx}: invalid score format")),
    }
}

fn valid_non_win_scores(p: usize, c: usize) -> Vec<Score> {
    let mut v = Vec::new();
    for a in 0..p {
        for b in 0..=(p - a) {
            if a + 1 == p && b == 1 {
                continue;
            }
            if a + b + c < 2 * p {
                continue;
            }
            v.push((a as u8, b as u8));
        }
    }
    v
}

fn max_cap(p: usize, c: usize, d: usize) -> usize {
    let m = valid_non_win_scores(p, c).len();
    let mut cap = 0usize;
    for _ in 0..d {
        cap = 1 + m.saturating_mul(cap);
    }
    cap
}

fn parse_perm(raw: Option<&Json>, n: usize, ctx: &str) -> Result<Vec<usize>, String> {
    let Some(j) = raw else {
        return Ok((0..n).collect());
    };
    let arr = j.as_arr(ctx)?;
    if arr.len() != n {
        return Err(format!("{ctx}: expected length {n}, got {}", arr.len()));
    }
    let mut perm = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    for (i, item) in arr.iter().enumerate() {
        let v = item.as_usize(&format!("{ctx}[{i}]"))?;
        if v >= n {
            return Err(format!("{ctx}[{i}]: {v} >= {n}"));
        }
        if seen[v] {
            return Err(format!("{ctx}: duplicate entry {v} in permutation"));
        }
        seen[v] = true;
        perm.push(v);
    }
    Ok(perm)
}

#[inline]
fn apply_sym(pi: &[usize], tau: &[usize], code: &[u8]) -> Code {
    pi.iter().map(|&idx| tau[code[idx] as usize] as u8).collect()
}

// ============================================================================
// 3. Upper-Bound Certificate Verification
// ============================================================================

fn normalize_upper(
    p: usize,
    c: usize,
    raw: &BTreeMap<String, Json>,
) -> Result<(usize, Vec<(Code, HashMap<Score, usize>)>), String> {
    if let Some(j_nodes) = raw.get("nodes") {
        let arr = j_nodes.as_arr("upper.nodes")?;
        if arr.is_empty() {
            return Err("upper.nodes must not be empty".to_string());
        }
        let root = raw.get("root").map(|v| v.as_usize("upper.root")).transpose()?.unwrap_or(0);
        if root >= arr.len() {
            return Err(format!("upper.root {root} out of range"));
        }
        let mut nodes = Vec::with_capacity(arr.len());
        for (idx, jn) in arr.iter().enumerate() {
            let obj = jn.as_obj(&format!("upper.nodes[{idx}]"))?;
            let g_raw = obj.get("guess").ok_or_else(|| format!("upper.nodes[{idx}] missing guess"))?;
            let g = parse_code(g_raw, p, c, &format!("upper.nodes[{idx}].guess"))?;
            let mut edges = HashMap::new();
            if let Some(je) = obj.get("edges") {
                match je {
                    Json::Obj(m) => {
                        for (k_s, v_t) in m {
                            let sc = parse_score(&Json::Str(k_s.clone()), p, "edge")?;
                            let tgt = v_t.as_usize("edge.target")?;
                            if tgt >= arr.len() {
                                return Err(format!("upper.nodes[{idx}] edge target {tgt} out of bounds"));
                            }
                            if edges.insert(sc, tgt).is_some() {
                                return Err(format!("upper.nodes[{idx}] duplicate score {sc:?}"));
                            }
                        }
                    }
                    Json::Arr(elist) => {
                        for e in elist {
                            let (sc, tgt) = match e {
                                Json::Arr(pair) if pair.len() == 2 => {
                                    (parse_score(&pair[0], p, "edge.sc")?, pair[1].as_usize("edge.to")?)
                                }
                                Json::Obj(em) => {
                                    let sc_j = em.get("score").ok_or("edge missing score")?;
                                    let to_j = em.get("child").or_else(|| em.get("to")).ok_or("edge missing to")?;
                                    (parse_score(sc_j, p, "edge.sc")?, to_j.as_usize("edge.to")?)
                                }
                                _ => return Err("Malformed edge in upper.nodes".to_string()),
                            };
                            if tgt >= arr.len() {
                                return Err(format!("upper.nodes[{idx}] edge target {tgt} out of bounds"));
                            }
                            if edges.insert(sc, tgt).is_some() {
                                return Err(format!("upper.nodes[{idx}] duplicate score {sc:?}"));
                            }
                        }
                    }
                    _ => return Err("upper.edges must be array or object".to_string()),
                }
            }
            nodes.push((g, edges));
        }
        return Ok((root, nodes));
    }

    let tree = raw.get("tree").unwrap_or_else(|| panic!());
    fn build(
        sub: &Json,
        p: usize,
        c: usize,
        nodes: &mut Vec<(Code, HashMap<Score, usize>)>,
    ) -> Result<usize, String> {
        match sub {
            Json::Str(_) | Json::Arr(_) => {
                let g = parse_code(sub, p, c, "leaf")?;
                let id = nodes.len();
                nodes.push((g, HashMap::new()));
                Ok(id)
            }
            Json::Obj(m) => {
                let g = parse_code(m.get("guess").ok_or("tree node missing guess")?, p, c, "tree.guess")?;
                let id = nodes.len();
                nodes.push((g.clone(), HashMap::new()));
                let mut edges = HashMap::new();
                if let Some(ch) = m.get("children").or_else(|| m.get("edges")) {
                    for (k_s, child_j) in ch.as_obj("tree.children")? {
                        let sc = parse_score(&Json::Str(k_s.clone()), p, "tree.edge")?;
                        if sc == (p as u8, 0) {
                            continue;
                        }
                        let cid = build(child_j, p, c, nodes)?;
                        if edges.insert(sc, cid).is_some() {
                            return Err(format!("Duplicate edge {sc:?}"));
                        }
                    }
                }
                nodes[id] = (g, edges);
                Ok(id)
            }
            _ => Err("Invalid tree node".to_string()),
        }
    }
    let mut nodes = Vec::new();
    let root = build(tree, p, c, &mut nodes)?;
    Ok((root, nodes))
}

fn verify_upper(p: usize, c: usize, k: usize, raw: &BTreeMap<String, Json>) -> Result<(usize, usize), String> {
    if k < 1 {
        return Err("Upper bound k must be >= 1".to_string());
    }
    let secrets = enumerate_codes(p, c)?;
    let (root, nodes) = normalize_upper(p, c, raw)?;
    let mut worst = 0usize;

    for s in &secrets {
        let mut u = root;
        let mut step = 1usize;
        loop {
            if step > k {
                return Err(format!("Secret {s:?} exceeded k={k}"));
            }
            let (ref g, ref edges) = nodes[u];
            let fb = feedback(g, s);
            if g == s {
                if fb != (p as u8, 0) {
                    return Err("Internal feedback mismatch on g == s".to_string());
                }
                if step > worst {
                    worst = step;
                }
                break;
            }
            if step == k {
                return Err(format!("Secret {s:?} NOT guessed within k={k} steps"));
            }
            u = *edges.get(&fb).ok_or_else(|| {
                format!("Secret {s:?} at step {step} (node {u}): missing edge for {fb:?}")
            })?;
            step += 1;
        }
    }
    Ok((secrets.len(), worst))
}

// ============================================================================
// 4. Lower-Bound Certificate Verification
// ============================================================================

struct VerifiedLB {
    depth: usize,
    cands: Vec<Code>,
}

fn filter_bucket(cands: &[Code], g: &[u8], sc: Score) -> Vec<Code> {
    cands.iter().filter(|s| s.as_slice() != g && feedback(g, s) == sc).cloned().collect()
}

fn check_reason(
    p: usize,
    c: usize,
    cur_idx: usize,
    verified: &[VerifiedLB],
    cands: &[Code],
    m: usize,
    g: &[u8],
    exp_sc: Option<Score>,
    reason: &BTreeMap<String, Json>,
    ctx: &str,
) -> Result<Score, String> {
    let rtype = reason.get("type").ok_or("reason missing type")?.as_str(ctx)?;
    match rtype {
        "cap_leaf" => {
            let sc = parse_score(reason.get("score").ok_or("cap_leaf missing score")?, p, ctx)?;
            if let Some(esc) = exp_sc {
                if sc != esc {
                    return Err(format!("{ctx}: score mismatch"));
                }
            }
            let b_len = cands.iter().filter(|s| s.as_slice() != g && feedback(g, s) == sc).count();
            let cap = max_cap(p, c, m);
            if b_len <= cap {
                return Err(format!("{ctx}: bucket size {b_len} <= max_cap {cap}"));
            }
            Ok(sc)
        }
        "collision_pair" => {
            if m != 1 {
                return Err(format!("{ctx}: collision_pair requires m=1, got {m}"));
            }
            let i1 = reason.get("i1").ok_or("missing i1")?.as_usize(ctx)?;
            let i2 = reason.get("i2").ok_or("missing i2")?.as_usize(ctx)?;
            let s1 = cands.get(i1).ok_or("i1 out of range")?;
            let s2 = cands.get(i2).ok_or("i2 out of range")?;
            if s1 == s2 || s1.as_slice() == g || s2.as_slice() == g {
                return Err(format!("{ctx}: invalid collision_pair secrets"));
            }
            let sc1 = feedback(g, s1);
            let sc2 = feedback(g, s2);
            if sc1 != sc2 {
                return Err(format!("{ctx}: collision_pair feedback mismatch {sc1:?} != {sc2:?}"));
            }
            if let Some(esc) = exp_sc {
                if sc1 != esc {
                    return Err(format!("{ctx}: score mismatch"));
                }
            }
            Ok(sc1)
        }
        "child_ref" => {
            let sc = parse_score(reason.get("score").ok_or("missing score")?, p, ctx)?;
            if let Some(esc) = exp_sc {
                if sc != esc {
                    return Err(format!("{ctx}: score mismatch"));
                }
            }
            let ref_idx = reason
                .get("ref_idx")
                .or_else(|| reason.get("refIdx"))
                .ok_or("missing ref_idx")?
                .as_usize(ctx)?;
            if ref_idx >= cur_idx {
                return Err(format!("{ctx}: ref_idx {ref_idx} >= cur_idx {cur_idx}"));
            }
            let ref_node = &verified[ref_idx];
            if m > ref_node.depth {
                return Err(format!("{ctx}: m={m} > ref depth {}", ref_node.depth));
            }
            let pi = parse_perm(reason.get("pi"), p, ctx)?;
            let tau = parse_perm(reason.get("tau"), c, ctx)?;
            let bucket_set: HashSet<Code> = filter_bucket(cands, g, sc).into_iter().collect();
            for s in &ref_node.cands {
                let mapped = apply_sym(&pi, &tau, s);
                if !bucket_set.contains(&mapped) {
                    return Err(format!("{ctx}: child_ref mapped secret not in bucket"));
                }
            }
            Ok(sc)
        }
        _ => Err(format!("{ctx}: unknown reason '{rtype}'")),
    }
}

fn verify_lower(p: usize, c: usize, d: usize, raw: &BTreeMap<String, Json>) -> Result<usize, String> {
    let all_codes = enumerate_codes(p, c)?;
    let all_set: HashSet<Code> = all_codes.iter().cloned().collect();
    let j_nodes = raw.get("nodes").ok_or("lower missing nodes")?.as_arr("lower.nodes")?;
    if j_nodes.is_empty() {
        return Err("lower.nodes empty".to_string());
    }
    let root_idx = raw
        .get("root_idx")
        .or_else(|| raw.get("rootIdx"))
        .map(|v| v.as_usize("root_idx"))
        .transpose()?
        .unwrap_or(j_nodes.len() - 1);
    if root_idx >= j_nodes.len() {
        return Err("lower.root_idx out of bounds".to_string());
    }

    let mut verified: Vec<VerifiedLB> = Vec::with_capacity(j_nodes.len());

    for (idx, jn) in j_nodes.iter().enumerate() {
        let ctx = format!("lower.nodes[{idx}]");
        let obj = jn.as_obj(&ctx)?;
        let ndepth = obj.get("depth").ok_or("missing depth")?.as_usize(&ctx)?;
        let is_full = obj
            .get("use_all_codes")
            .or_else(|| obj.get("useAllCodes"))
            .map(|v| v.as_bool(&ctx))
            .transpose()?
            .unwrap_or(false);

        let (cands, cand_set) = if is_full {
            (all_codes.clone(), all_set.clone())
        } else {
            let arr = obj
                .get("candidates")
                .or_else(|| obj.get("rawCandidates"))
                .ok_or_else(|| format!("{ctx}: missing candidates"))?
                .as_arr(&ctx)?;
            let mut cs = Vec::with_capacity(arr.len());
            let mut cset = HashSet::with_capacity(arr.len());
            for (j, rc) in arr.iter().enumerate() {
                let cd = parse_code(rc, p, c, &format!("{ctx}.cands[{j}]"))?;
                if !cset.insert(cd.clone()) {
                    return Err(format!("{ctx}: duplicate secret in candidates"));
                }
                cs.push(cd);
            }
            (cs, cset)
        };

        let rule = obj.get("rule").ok_or("missing rule")?.as_obj(&ctx)?;
        let rtype = rule.get("type").ok_or("rule missing type")?.as_str(&ctx)?;

        match rtype {
            "empty_depth" => {
                if ndepth != 0 || cands.is_empty() {
                    return Err(format!("{ctx}: empty_depth invalid"));
                }
            }
            "cap_bound" => {
                let cap = max_cap(p, c, ndepth);
                if cands.len() <= cap {
                    return Err(format!("{ctx}: |C|={} <= max_cap={cap}", cands.len()));
                }
            }
            "subsumed" => {
                let ref_idx = rule
                    .get("ref_idx")
                    .or_else(|| rule.get("refIdx"))
                    .ok_or("missing ref_idx")?
                    .as_usize(&ctx)?;
                if ref_idx >= idx {
                    return Err(format!("{ctx}: subsumed ref_idx {ref_idx} >= {idx}"));
                }
                let ref_node = &verified[ref_idx];
                if ndepth > ref_node.depth {
                    return Err(format!("{ctx}: depth > ref depth"));
                }
                let pi = parse_perm(rule.get("pi"), p, &ctx)?;
                let tau = parse_perm(rule.get("tau"), c, &ctx)?;
                for s in &ref_node.cands {
                    if !cand_set.contains(&apply_sym(&pi, &tau, s)) {
                        return Err(format!("{ctx}: subsumption failed"));
                    }
                }
            }
            "all_guesses_cap_bound" => {
                if ndepth < 1 {
                    return Err(format!("{ctx}: depth < 1"));
                }
                let m = ndepth - 1;
                let cap = max_cap(p, c, m);
                let mut counts = vec![0usize; (p + 1) * (p + 1)];
                for g in &all_codes {
                    counts.fill(0);
                    let mut ok = false;
                    for s in &cands {
                        if s == g {
                            continue;
                        }
                        let (a, b) = feedback(g, s);
                        let slot = (a as usize) * (p + 1) + (b as usize);
                        counts[slot] += 1;
                        if counts[slot] > cap {
                            ok = true;
                            break;
                        }
                    }
                    if !ok {
                        return Err(format!("{ctx}: all_guesses_cap_bound failed on guess {g:?}"));
                    }
                }
            }
            "branch_guesses" => {
                if ndepth < 1 {
                    return Err(format!("{ctx}: depth < 1"));
                }
                let m = ndepth - 1;
                let reps_arr = rule.get("reps").ok_or("missing reps")?.as_arr(&ctx)?;
                let entries_arr = rule.get("entries").ok_or("missing entries")?.as_arr(&ctx)?;
                let mut checked_reps: Vec<(Code, Score, Vec<Code>)> = Vec::with_capacity(reps_arr.len());
                let mut covered: HashSet<Code> = HashSet::with_capacity(all_codes.len());

                for (ri, rj) in reps_arr.iter().enumerate() {
                    let robj = rj.as_obj(&ctx)?;
                    let g_rep = parse_code(robj.get("guess").ok_or("rep missing guess")?, p, c, &ctx)?;
                    let sc_rep = parse_score(robj.get("score").ok_or("rep missing score")?, p, &ctx)?;
                    let rsn = robj.get("reason").ok_or("rep missing reason")?.as_obj(&ctx)?;
                    check_reason(
                        p, c, idx, &verified, &cands, m, &g_rep, Some(sc_rep), rsn,
                        &format!("{ctx}.reps[{ri}]"),
                    )?;
                    let bkt = filter_bucket(&cands, &g_rep, sc_rep);
                    covered.insert(g_rep.clone());
                    checked_reps.push((g_rep, sc_rep, bkt));
                }

                for (ei, ej) in entries_arr.iter().enumerate() {
                    let ectx = format!("{ctx}.entries[{ei}]");
                    let eobj = ej.as_obj(&ectx)?;
                    let g = parse_code(eobj.get("guess").ok_or("missing guess")?, p, c, &ectx)?;
                    let etype = eobj.get("type").ok_or("missing type")?.as_str(&ectx)?;
                    match etype {
                        "direct" => {
                            let rsn = eobj.get("reason").ok_or("missing reason")?.as_obj(&ectx)?;
                            check_reason(p, c, idx, &verified, &cands, m, &g, None, rsn, &ectx)?;
                            covered.insert(g);
                        }
                        "orbit_sym" => {
                            let rep_idx = eobj
                                .get("rep_idx")
                                .or_else(|| eobj.get("repIdx"))
                                .ok_or("missing rep_idx")?
                                .as_usize(&ectx)?;
                            let (ref g_rep, _, ref rep_bkt) =
                                *checked_reps.get(rep_idx).ok_or("rep_idx out of bounds")?;
                            let pi = parse_perm(eobj.get("pi"), p, &ectx)?;
                            let tau = parse_perm(eobj.get("tau"), c, &ectx)?;
                            if apply_sym(&pi, &tau, g_rep) != g {
                                return Err(format!("{ectx}: (pi,tau) does not map g_rep to g"));
                            }
                            if !is_full {
                                for s in rep_bkt {
                                    if !cand_set.contains(&apply_sym(&pi, &tau, s)) {
                                        return Err(format!(
                                            "{ectx}: UNSOUND SYMMETRY PRUNING: mapped secret not in C"
                                        ));
                                    }
                                }
                            }
                            covered.insert(g);
                        }
                        _ => return Err(format!("{ectx}: unknown entry type '{etype}'")),
                    }
                }

                if covered.len() != all_codes.len() {
                    return Err(format!(
                        "{ctx}: incomplete adaptive guess coverage ({}/{})",
                        covered.len(),
                        all_codes.len()
                    ));
                }
            }
            _ => return Err(format!("{ctx}: unknown rule '{rtype}'")),
        }

        verified.push(VerifiedLB { depth: ndepth, cands });
    }

    if d > verified[root_idx].depth {
        return Err(format!("Root depth {} < requested d={d}", verified[root_idx].depth));
    }
    Ok(verified.len())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("Usage: {} <cert.json>", args[0]);
        process::exit(2);
    }
    let run = || -> Result<(), String> {
        let text = fs::read_to_string(&args[1]).map_err(|e| e.to_string())?;
        let root_j = parse_json(&text)?;
        let bundle = root_j.as_obj("bundle")?;
        let p = bundle.get("p").ok_or("missing p")?.as_usize("p")?;
        let c = bundle.get("c").ok_or("missing c")?.as_usize("c")?;
        let sec_cnt = expected_secret_count(p, c)?;

        let mut ku_opt = None;
        let mut kl_opt = None;

        if let Some(up_j) = bundle.get("upper") {
            let up_obj = up_j.as_obj("upper")?;
            let k = bundle
                .get("k")
                .or_else(|| up_obj.get("k"))
                .ok_or("missing k")?
                .as_usize("k")?;
            let (_, worst) = verify_upper(p, c, k, up_obj)?;
            println!("[UPPER VERIFIED] AB({p},{c}) <= {k} (secrets={sec_cnt}, worst_steps={worst})");
            ku_opt = Some(k);
        }

        if let Some(lo_j) = bundle.get("lower") {
            let lo_obj = lo_j.as_obj("lower")?;
            let d = if let Some(dj) = lo_obj.get("d") {
                dj.as_usize("lower.d")?
            } else {
                let k = bundle.get("k").ok_or("missing k or lower.d")?.as_usize("k")?;
                k.checked_sub(1).ok_or("k must be >= 1")?
            };
            let dag_nodes = verify_lower(p, c, d, lo_obj)?;
            println!("[LOWER VERIFIED] AB({p},{c}) >= {} (refuted d={d}, dag_nodes={dag_nodes})", d + 1);
            kl_opt = Some(d + 1);
        }

        if let (Some(ku), Some(kl)) = (ku_opt, kl_opt) {
            if ku != kl {
                return Err(format!("Upper ({ku}) != Lower ({kl})"));
            }
            println!("[EXACT VERIFIED] AB({p},{c}) = {ku}");
        }
        Ok(())
    };

    if let Err(err) = run() {
        eprintln!("[REJECTED] {err}");
        process::exit(1);
    }
}
