/-
  ABVerify/UpperChecker.lean
  ==========================
  Independent executable certificate checker for Upper Bounds (`AB p c ≤ k`)
  and its machine-checked soundness theorem `checkUpper_sound`.

  Verification discipline:
  - Parses raw guesses and checks length `p`, alphabet `< c`, and `PairwiseDistinct`.
  - Ignores any candidate sets, bucket sizes, or depth claims from the searcher.
  - Independently enumerates `allCodes p c` and replays EVERY valid secret from `root`,
    recomputing `feedback g s` on every transition and requiring an actual `g = s` guess
    within `k` steps.
-/

import ABVerify.Enumeration
import ABVerify.Symmetry

namespace ABVerify

/-- Raw untrusted node in an upper-bound strategy tree / DAG. -/
structure RawUpperNode where
  guess : List Nat
  edges : List (Score × Nat)
  deriving Repr

/-- Raw untrusted upper-bound certificate. -/
structure RawUpperCert where
  root : Nat
  nodes : List RawUpperNode
  deriving Repr

/-- Convert `List Nat` into `List (Symbol c)`, failing if any symbol is `≥ c`. -/
def parseSymbols (c : Nat) : List Nat → Option (List (Symbol c))
  | [] => some []
  | x :: xs =>
    if hx : x < c then
      match parseSymbols c xs with
      | some rest => some (⟨x, hx⟩ :: rest)
      | none => none
    else
      none

/-- Parse and validate a raw code (`length = p`, all `< c`, `PairwiseDistinct`). -/
def parseCode (p c : Nat) (raw : List Nat) : Option (Code p c) :=
  match parseSymbols c raw with
  | none => none
  | some syms =>
    if hlen : syms.length = p then
      if hdist : checkDistinct syms = true then
        some ⟨syms, hlen, checkDistinct_eq_true_iff.mp hdist⟩
      else none
    else none

/-- Validated internal node: verified `Code p c` guess + outgoing `(Score × childIdx)` list. -/
abbrev CheckedUpperNode (p c : Nat) := Code p c × List (Score × Nat)

/-- Binary-indexed trie for `O(log N)` node lookup in both kernel reduction (`decide`/`rfl`)
    and compiled execution (`native_decide`), requiring zero extra correctness lemmas. -/
inductive NatTrie (α : Type) where
  | empty : NatTrie α
  | node : Option α → NatTrie α → NatTrie α → NatTrie α

def NatTrie.insertAux {α : Type} : Nat → Nat → α → NatTrie α → NatTrie α
  | 0, _, val, .empty => .node (some val) .empty .empty
  | 0, _, val, .node _ l r => .node (some val) l r
  | fuel + 1, k, val, t =>
    let cur := match t with | .empty => none | .node v _ _ => v
    let l := match t with | .empty => .empty | .node _ l _ => l
    let r := match t with | .empty => .empty | .node _ _ r => r
    if k = 0 then
      .node (some val) l r
    else if k % 2 = 0 then
      .node cur (NatTrie.insertAux fuel (k / 2) val l) r
    else
      .node cur l (NatTrie.insertAux fuel (k / 2) val r)

def NatTrie.get? {α : Type} : Nat → Nat → NatTrie α → Option α
  | _, _, .empty => none
  | 0, _, .node v _ _ => v
  | fuel + 1, k, .node v l r =>
    if k = 0 then v
    else if k % 2 = 0 then NatTrie.get? fuel (k / 2) l
    else NatTrie.get? fuel (k / 2) r

def trieBits : Nat := 20

def buildUpperTrie (p c : Nat) : Nat → List RawUpperNode → Option (NatTrie (CheckedUpperNode p c))
  | _, [] => some .empty
  | idx, node :: rest =>
    match parseCode p c node.guess, buildUpperTrie p c (idx + 1) rest with
    | some g, some t => some (NatTrie.insertAux trieBits idx (g, node.edges) t)
    | _, _ => none

def findEdgeTarget (sc : Score) : List (Score × Nat) → Option Nat
  | [] => none
  | (lbl, target) :: rest => if lbl = sc then some target else findEdgeTarget sc rest

def getNodeGuess {p c : Nat} (nodes : NatTrie (CheckedUpperNode p c))
    (fallback : Code p c) (u : Nat) : Code p c :=
  match NatTrie.get? trieBits u nodes with
  | some (g, _) => g
  | none => fallback

def lookupNodeEdge {p c : Nat} (nodes : NatTrie (CheckedUpperNode p c))
    (u : Nat) (sc : Score) : Option Nat :=
  match NatTrie.get? trieBits u nodes with
  | some (_, edges) => findEdgeTarget sc edges
  | none => none

/-- Follow history `h` from starting node `u` in the strategy certificate. -/
def walkUpperCert {p c : Nat} (nodes : NatTrie (CheckedUpperNode p c))
    (u : Nat) : History p c → Nat
  | [] => u
  | (_, sc) :: rest =>
    match lookupNodeEdge nodes u sc with
    | some v => walkUpperCert nodes v rest
    | none => walkUpperCert nodes 0 rest

theorem walkUpperCert_append_singleton {p c : Nat}
    (nodes : NatTrie (CheckedUpperNode p c)) (u : Nat)
    (h : History p c) (entry : Code p c × Score) :
    walkUpperCert nodes u (h ++ [entry]) =
      match lookupNodeEdge nodes (walkUpperCert nodes u h) entry.2 with
      | some v => v
      | none => 0 := by
  induction h generalizing u with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.cons_append, walkUpperCert]
    cases hedge : lookupNodeEdge nodes u head.2 with
    | none =>
      exact ih 0
    | some v =>
      exact ih v

/-- Construct a total `Strategy p c` from validated upper-bound certificate nodes. -/
def certToStrategy {p c : Nat} (nodes : NatTrie (CheckedUpperNode p c))
    (fallback : Code p c) (root : Nat) : Strategy p c :=
  fun h => getNodeGuess nodes fallback (walkUpperCert nodes root h)

/-- Replay a single secret `s` from node `u` with `fuel` guesses remaining.
    Recomputes `feedback g s` from scratch and requires literal `g = s` before fuel runs out. -/
def replaySecret {p c : Nat} (nodes : NatTrie (CheckedUpperNode p c))
    (fallback : Code p c) (u : Nat) (s : Code p c) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let g := getNodeGuess nodes fallback u
    if g = s then
      true
    else
      match lookupNodeEdge nodes u (feedback g s) with
      | some v => replaySecret nodes fallback v s fuel
      | none => false

/-- Top-level boolean upper-bound certificate checker. -/
def checkUpper (p c k : Nat) (cert : RawUpperCert) : Bool :=
  match buildUpperTrie p c 0 cert.nodes with
  | none => false
  | some nodes =>
    match NatTrie.get? trieBits cert.root nodes with
    | none => false
    | some (rootGuess, _) =>
      allBool (fun s => replaySecret nodes rootGuess cert.root s k) (allCodes p c)

theorem replaySecret_sound {p c : Nat}
    (nodes : NatTrie (CheckedUpperNode p c)) (fallback : Code p c) (root : Nat)
    (s : Code p c) (h : History p c) (fuel : Nat)
    (hrep : replaySecret nodes fallback (walkUpperCert nodes root h) s fuel = true) :
    solvesFrom (certToStrategy nodes fallback root) s h fuel := by
  induction fuel generalizing h with
  | zero =>
    simp [replaySecret] at hrep
  | succ fuel ih =>
    simp only [replaySecret] at hrep
    simp only [solvesFrom, certToStrategy]
    by_cases hgs : getNodeGuess nodes fallback (walkUpperCert nodes root h) = s
    · exact Or.inl hgs
    · rw [if_neg hgs] at hrep
      cases hedge :
          lookupNodeEdge nodes (walkUpperCert nodes root h)
            (feedback (getNodeGuess nodes fallback (walkUpperCert nodes root h)) s) with
      | none =>
        rw [hedge] at hrep
        cases hrep
      | some v =>
        rw [hedge] at hrep
        right
        apply ih (h ++ [(getNodeGuess nodes fallback (walkUpperCert nodes root h),
          feedback (getNodeGuess nodes fallback (walkUpperCert nodes root h)) s)])
        rw [walkUpperCert_append_singleton, hedge]
        exact hrep

/-- **Upper-Bound Certificate Soundness Theorem**:
    If `checkUpper p c k cert = true`, there exists a valid adaptive strategy solving
    every secret `s : Code p c` within `k` guesses. -/
theorem checkUpper_sound {p c k : Nat} (cert : RawUpperCert)
    (hok : checkUpper p c k cert = true) :
    ∃ strategy : Strategy p c, ∀ secret : Code p c, solvesWithin strategy secret k := by
  simp only [checkUpper] at hok
  cases hnodes : buildUpperTrie p c 0 cert.nodes with
  | none =>
    rw [hnodes] at hok; cases hok
  | some nodes =>
    rw [hnodes] at hok
    cases hroot : NatTrie.get? trieBits cert.root nodes with
    | none =>
      simp [checkUpper, hnodes, hroot] at hok
    | some rootPair =>
      have hok' : allBool (fun s => replaySecret nodes rootPair.1 cert.root s k) (allCodes p c) = true := by
        simpa [checkUpper, hnodes, hroot] using hok
      let fallback := rootPair.1
      refine ⟨certToStrategy nodes fallback cert.root, ?_⟩
      intro s
      have hall := (allBool_eq_true_iff.mp hok') s (mem_allCodes s)
      exact replaySecret_sound nodes fallback cert.root s [] k hall

end ABVerify
