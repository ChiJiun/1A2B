/-
  ABVerify/Spec.lean
  ==================
  Trusted Mathematical Specification of Generalized AB(p, c) Without Repetition.

  Game rules encoded here (Trusted Computing Base):
  - `p` = code length, `c` = alphabet size (`Symbol c = Fin c`), `p ≤ c`.
  - Both secrets and legal guesses have type `Code p c`: length-`p` sequences of
    pairwise distinct symbols from `Fin c`.
  - `feedback g s = (A, B)` where:
      `A` = exact positional matches (`g[i] = s[i]`),
      `B` = common symbol count minus `A` (proved equal to misplaced matches).
  - Adaptive `Strategy p c := History p c → Code p c` inspects the full history
    and outputs a legal (duplicate-free) guess at every step.
  - `solvesWithin strategy secret k`: `strategy` must literally guess `secret`
    within at most `k` guesses (`1`-indexed: guessing on the first move uses `1` step;
    `k = 0` is always `False`; merely narrowing candidates to size `1` does NOT win).
  - `AB p c`: minimum `k` such that some adaptive strategy solves all valid secrets
    within `k` guesses.
-/

namespace ABVerify

/-- Alphabet of `c` distinct symbols `{0, 1, ..., c - 1}`. -/
abbrev Symbol (c : Nat) := Fin c

/-- Self-contained membership boolean check on lists. -/
def inList {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else inList x ys

theorem inList_eq_true_iff {α : Type} [DecidableEq α] {x : α} {ys : List α} :
    inList x ys = true ↔ x ∈ ys := by
  induction ys with
  | nil =>
    simp [inList]
  | cons y ys ih =>
    simp only [inList]
    split
    · next hxy =>
      subst hxy
      simp
    · next hxy =>
      simp [ih, hxy]

theorem inList_eq_false_iff {α : Type} [DecidableEq α] {x : α} {ys : List α} :
    inList x ys = false ↔ x ∉ ys := by
  cases h : inList x ys
  · simp [← inList_eq_true_iff, h]
  · simp [← inList_eq_true_iff, h]

/-- Pairwise distinctness of a list of symbols (no repeated symbols). -/
inductive PairwiseDistinct {α : Type} : List α → Prop where
  | nil : PairwiseDistinct []
  | cons {x : α} {xs : List α} :
      (∀ y ∈ xs, x ≠ y) → PairwiseDistinct xs → PairwiseDistinct (x :: xs)

/-- Executable boolean check for `PairwiseDistinct`. -/
def checkDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (!inList x xs) && checkDistinct xs

theorem checkDistinct_eq_true_iff {α : Type} [DecidableEq α] {xs : List α} :
    checkDistinct xs = true ↔ PairwiseDistinct xs := by
  induction xs with
  | nil =>
     constructor
     · intro _; exact .nil
     · intro _; rfl
  | cons x xs ih =>
    simp only [checkDistinct]
    cases hin : inList x xs
    · simp only [Bool.not_false, Bool.true_and, ih]
      have hnot : x ∉ xs := inList_eq_false_iff.mp hin
      constructor
      · intro hpd
        refine .cons ?_ hpd
        intro y hy hxy
        subst hxy
        exact hnot hy
      · intro h
        cases h with
        | cons hne hpd => exact hpd
    · have hmem : x ∈ xs := inList_eq_true_iff.mp hin
      constructor
      · intro h
        simp [hin] at h
      · intro hpd
        cases hpd with
        | cons hne _ =>
          have hbad : False := hne x hmem rfl
          cases hbad

instance instDecidablePairwiseDistinct {α : Type} [DecidableEq α] (xs : List α) :
    Decidable (PairwiseDistinct xs) :=
  if h : checkDistinct xs = true then
    isTrue (checkDistinct_eq_true_iff.mp h)
  else
    isFalse (fun hp => h (checkDistinct_eq_true_iff.mpr hp))

/-- A valid code in `AB(p, c)`: length `p`, symbols in `Fin c`, pairwise distinct.
    Both secrets and legal guesses share this exact type. -/
structure Code (p c : Nat) where
  syms : List (Symbol c)
  length_eq : syms.length = p
  distinct : PairwiseDistinct syms

theorem Code.ext {p c : Nat} {a b : Code p c} (h : a.syms = b.syms) : a = b := by
  cases a; cases b; cases h; rfl

instance instDecidableEqCode {p c : Nat} : DecidableEq (Code p c) := fun a b =>
  if h : a.syms = b.syms then
    isTrue (Code.ext h)
  else
    isFalse (fun hab => h (congrArg Code.syms hab))

/-- Feedback score `(A, B)`. -/
abbrev Score := Nat × Nat

/-- Count elements in `xs` satisfying boolean predicate `pred`. -/
def countMatching {α : Type} (pred : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if pred x then 1 else 0) + countMatching pred xs

/-- Exact positional matches (`A` / bulls). -/
def exactMatches {α : Type} [DecidableEq α] : List α → List α → Nat
  | x :: xs, y :: ys => (if x = y then 1 else 0) + exactMatches xs ys
  | _, _ => 0

/-- Total symbols of `gs` that appear anywhere in `ss`. -/
def commonCount {α : Type} [DecidableEq α] (gs ss : List α) : Nat :=
  countMatching (fun x => inList x ss) gs

/-- Misplaced matches: positions where `gs[i] ≠ ss[i]` yet `gs[i] ∈ full_ss`. -/
def misplacedAux {α : Type} [DecidableEq α] (full_ss : List α) : List α → List α → Nat
  | x :: xs, y :: ys =>
    (if x ≠ y ∧ inList x full_ss = true then 1 else 0) + misplacedAux full_ss xs ys
  | _, _ => 0

/-- Official `AB(p, c)` feedback `(A, B)`:
    `A` = exact positional matches,
    `B` = common-symbol count minus `A`. -/
def feedback {p c : Nat} (g s : Code p c) : Score :=
  let a := exactMatches g.syms s.syms
  let common := commonCount g.syms s.syms
  (a, common - a)

/-! ### Specification Sanity Lemmas for `feedback` -/

theorem exactMatches_plus_misplaced {α : Type} [DecidableEq α]
    (full_ss gs ss : List α)
    (hlen : gs.length = ss.length)
    (hsub : ∀ y ∈ ss, inList y full_ss = true) :
    exactMatches gs ss + misplacedAux full_ss gs ss =
      countMatching (fun x => inList x full_ss) gs := by
  induction gs generalizing ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ss with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hy : inList y full_ss = true := hsub y (by simp)
      have hsub' : ∀ z ∈ ys, inList z full_ss = true :=
        fun z hz => hsub z (by simp [hz])
      have hrec := ih ys hlen hsub'
      simp only [exactMatches, misplacedAux, countMatching]
      by_cases hxy : x = y
      · subst hxy
        simp [hy, ← hrec]
        omega
      · by_cases hmem : inList x full_ss = true
        · simp [hxy, hmem, ← hrec]
          omega
        · have hmemf : inList x full_ss = false := by
            cases h : inList x full_ss <;> simp_all
          simp [hxy, hmem, hmemf, ← hrec]

/-- `A + B = commonCount`, proving `A ≤ commonCount` (no truncated subtraction underflow)
    and proving `B` equals misplaced matches (properly excluding `A`). -/
theorem feedback_cows_eq_misplaced {p c : Nat} (g s : Code p c) :
    (feedback g s).2 = misplacedAux s.syms g.syms s.syms := by
  have hlen : g.syms.length = s.syms.length := by rw [g.length_eq, s.length_eq]
  have hsub : ∀ y ∈ s.syms, inList y s.syms = true :=
    fun y hy => inList_eq_true_iff.mpr hy
  have hsum := exactMatches_plus_misplaced s.syms g.syms s.syms hlen hsub
  simp only [feedback, commonCount]
  omega

theorem feedback_sum_eq_common {p c : Nat} (g s : Code p c) :
    (feedback g s).1 + (feedback g s).2 = commonCount g.syms s.syms := by
  have hlen : g.syms.length = s.syms.length := by rw [g.length_eq, s.length_eq]
  have hsub : ∀ y ∈ s.syms, inList y s.syms = true :=
    fun y hy => inList_eq_true_iff.mpr hy
  have hsum := exactMatches_plus_misplaced s.syms g.syms s.syms hlen hsub
  rw [feedback_cows_eq_misplaced]
  exact hsum

theorem exactMatches_le_length {α : Type} [DecidableEq α] (xs ys : List α) :
    exactMatches xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [exactMatches]
  | cons x xs ih =>
    cases ys with
    | nil => simp [exactMatches]
    | cons y ys =>
      simp only [exactMatches, List.length_cons]
      have h := ih ys
      split <;> omega

theorem exactMatches_eq_length_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hlen : xs.length = ys.length) :
    exactMatches xs ys = xs.length ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [exactMatches]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [exactMatches, List.length_cons]
      have hle := exactMatches_le_length xs ys
      by_cases hxy : x = y
      · subst hxy
        have h1 : (if x = x then 1 else 0) + exactMatches xs ys = xs.length + 1 ↔
            exactMatches xs ys = xs.length := by
          constructor
          · intro h
            simp at h
            omega
          · intro h
            simp
            omega
        rw [h1, ih hlen]
        simp
      · have h0 : (if x = y then 1 else 0) = 0 := if_neg hxy
        rw [h0]
        constructor
        · intro heq; omega
        · intro heq; cases heq; exact absurd rfl hxy

/-- Winning feedback `(p, 0)` occurs if and only if the guess literally equals the secret. -/
theorem feedback_eq_win_iff {p c : Nat} {g s : Code p c} :
    feedback g s = (p, 0) ↔ g = s := by
  have hlen : g.syms.length = s.syms.length := by rw [g.length_eq, s.length_eq]
  constructor
  · intro hfb
    have ha : exactMatches g.syms s.syms = g.syms.length := by
      have h1 : (feedback g s).1 = p := congrArg Prod.fst hfb
      simpa [feedback, g.length_eq] using h1
    exact Code.ext ((exactMatches_eq_length_iff hlen).mp ha)
  · intro hgs
    subst hgs
    have ha : exactMatches g.syms g.syms = p := by
      have hlen : g.syms.length = g.syms.length := rfl
      have hmatches : exactMatches g.syms g.syms = g.syms.length :=
        (exactMatches_eq_length_iff hlen).mpr rfl
      simpa [g.length_eq] using hmatches
    have hsub : ∀ y ∈ g.syms, inList y g.syms = true :=
      fun y hy => inList_eq_true_iff.mpr hy
    have hmis : misplacedAux g.syms g.syms g.syms = 0 := by
      have self_zero {α : Type} [DecidableEq α] (full xs : List α) :
          misplacedAux full xs xs = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [misplacedAux, ih]
      exact self_zero g.syms g.syms
    have hb : (feedback g g).2 = 0 := by
      rw [feedback_cows_eq_misplaced, hmis]
    exact Prod.ext ha hb

/-! ### Adaptive Strategies, Gameplay, and Optimal Worst-Case Complexity `AB(p, c)` -/

/-- Full turn-by-turn history observed by the adaptive player. -/
abbrev History (p c : Nat) := List (Code p c × Score)

/-- Deterministic adaptive strategy: maps any observed history to a legal duplicate-free guess.
    Note: Probe guesses outside the current consistent candidate set ARE allowed, as long as
    they are legal `Code p c` values (pairwise distinct symbols). -/
def Strategy (p c : Nat) := History p c → Code p c

/-- Gameplay from starting history `h` with `k` guesses remaining.
    - `k = 0`: `False` (0 guesses cannot guess any secret, even if uniquely known).
    - `k + 1`: player guesses `g = σ h`; if `g = s`, secret is solved (counting this final guess!);
      otherwise `k` guesses remain with `(g, feedback g s)` appended to history. -/
def solvesFrom {p c : Nat} (σ : Strategy p c) (s : Code p c) (h : History p c) : Nat → Prop
  | 0 => False
  | k + 1 =>
    let g := σ h
    g = s ∨ solvesFrom σ s (h ++ [(g, feedback g s)]) k

/-- `σ` solves `s` within at most `k` guesses starting from the empty history. -/
def solvesWithin {p c : Nat} (σ : Strategy p c) (s : Code p c) (k : Nat) : Prop :=
  solvesFrom σ s [] k

@[simp]
theorem not_solvesWithin_zero {p c : Nat} (σ : Strategy p c) (s : Code p c) :
    ¬ solvesWithin σ s 0 :=
  id

theorem solvesWithin_one_iff {p c : Nat} (σ : Strategy p c) (s : Code p c) :
    solvesWithin σ s 1 ↔ σ [] = s := by
  simp [solvesWithin, solvesFrom]

theorem solvesFrom_mono {p c : Nat} {σ : Strategy p c} {s : Code p c} {h : History p c}
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (hsol : solvesFrom σ s h k₁) :
    solvesFrom σ s h k₂ := by
  induction k₁ generalizing k₂ h with
  | zero => cases hsol
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [solvesFrom] at hsol ⊢
      cases hsol with
      | inl heq => exact Or.inl heq
      | inr hrest => exact Or.inr (ih (by omega) hrest)

theorem solvesWithin_mono {p c : Nat} {σ : Strategy p c} {s : Code p c}
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (hsol : solvesWithin σ s k₁) :
    solvesWithin σ s k₂ :=
  solvesFrom_mono hk hsol

/-- History-shifting equivalence: adaptive play from history `h` is equivalent to
    adaptive play from `[]` under the prefix-shifted strategy `fun h' => σ (h ++ h')`. -/
theorem solvesFrom_shift {p c : Nat} (σ : Strategy p c) (s : Code p c)
    (h h' : History p c) (k : Nat) :
    solvesFrom (fun rest => σ (h ++ rest)) s h' k ↔ solvesFrom σ s (h ++ h') k := by
  induction k generalizing h' with
  | zero => rfl
  | succ k ih =>
    simp only [solvesFrom]
    rw [List.append_assoc]
    have hrec := ih (h' ++ [(σ (h ++ h'), feedback (σ (h ++ h')) s)])
    constructor
    · intro hsol
      cases hsol with
      | inl heq => exact Or.inl heq
      | inr hr => exact Or.inr (hrec.mp hr)
    · intro hsol
      cases hsol with
      | inl heq => exact Or.inl heq
      | inr hr => exact Or.inr (hrec.mpr hr)

/-- `Achievable p c k`: there exists an adaptive strategy solving all secrets in `≤ k` guesses. -/
def Achievable (p c k : Nat) : Prop :=
  ∃ strategy : Strategy p c, ∀ secret : Code p c, solvesWithin strategy secret k

theorem achievable_mono {p c k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (h : Achievable p c k₁) :
    Achievable p c k₂ :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, fun s => solvesWithin_mono hk (hσ s)⟩

/-! ### Classical Minimum and Definition of `AB p c` (`optimalWorstCase`) -/

section ClassicalMin
open Classical

/-- Scan `curr, curr + 1, ..., curr + rem` for the first `n` satisfying `P n`. -/
noncomputable def findFirst (P : Nat → Prop) : Nat → Nat → Nat
  | curr, 0 => curr
  | curr, rem + 1 =>
    if P curr then curr else findFirst P (curr + 1) rem

theorem findFirst_spec {P : Nat → Prop} (curr rem : Nat) (h : P (curr + rem)) :
    P (findFirst P curr rem) := by
  induction rem generalizing curr with
  | zero => simpa [findFirst] using h
  | succ rem ih =>
    simp only [findFirst]
    split
    · next hp => exact hp
    · next _ =>
      apply ih (curr + 1)
      have heq : curr + 1 + rem = curr + (rem + 1) := by omega
      rwa [heq]

theorem findFirst_min {P : Nat → Prop} (curr rem j : Nat)
    (hge : curr ≤ j) (hlt : j < findFirst P curr rem) : ¬ P j := by
  induction rem generalizing curr with
  | zero =>
    simp [findFirst] at hlt
    omega
  | succ rem ih =>
    simp only [findFirst] at hlt
    split at hlt
    · omega
    · next hnot =>
      by_cases hcj : j = curr
      · subst hcj; exact hnot
      · exact ih (curr + 1) (by omega) hlt

/-- Optimal worst-case number of guesses `AB(p, c)` for Generalized AB without repetition. -/
noncomputable def AB (p c : Nat) : Nat :=
  if h : ∃ k, Achievable p c k then
    findFirst (Achievable p c) 0 (Classical.choose h)
  else
    0

/-- Alias matching specification terminology. -/
noncomputable abbrev optimalWorstCase (p c : Nat) : Nat := AB p c

/-- Exactness decomposition theorem:
    Proving both the Upper Bound (`≤ k`) and Lower Bound (`> k - 1`) establishes `AB p c = k`. -/
theorem ab_eq_of_bounds {p c k : Nat} (hk : 1 ≤ k)
    (hub : ∃ strategy : Strategy p c, ∀ secret : Code p c, solvesWithin strategy secret k)
    (hlb : ∀ strategy : Strategy p c, ∃ secret : Code p c, ¬ solvesWithin strategy secret (k - 1)) :
    AB p c = k := by
  have hex : ∃ n, Achievable p c n := ⟨k, hub⟩
  unfold AB
  rw [dif_pos hex]
  let k₀ := Classical.choose hex
  have hk₀ : Achievable p c k₀ := Classical.choose_spec hex
  have hm_spec : Achievable p c (findFirst (Achievable p c) 0 k₀) :=
    findFirst_spec 0 k₀ (by simpa using hk₀)
  have hm_min : ∀ j < findFirst (Achievable p c) 0 k₀, ¬ Achievable p c j :=
    fun j hj => findFirst_min 0 k₀ j (Nat.zero_le j) hj
  have hle : findFirst (Achievable p c) 0 k₀ ≤ k :=
    Classical.byContradiction fun hgt =>
      hm_min k (by omega) hub
  have hge : k ≤ findFirst (Achievable p c) 0 k₀ :=
    Classical.byContradiction fun hlt =>
      let ⟨σ, hσ⟩ := achievable_mono (k₂ := k - 1) (by omega) hm_spec
      let ⟨s, hs⟩ := hlb σ
      hs (hσ s)
  change findFirst (Achievable p c) 0 k₀ = k
  omega

end ClassicalMin

end ABVerify
