/-
  ABVerify/LowerChecker.lean
  ==========================
  Independent executable certificate checker for Lower Bounds (`AB p c ≥ k`, i.e.,
  no adaptive strategy solves all secrets within `d = k - 1` guesses) and its
  machine-checked soundness theorem `checkLower_sound`.

  Supported machine-verified impossibility rules at a DAG node `(C, d)`:
  1. `emptyDepth`: `d = 0` and `C ≠ []`.
  2. `capBound`: `PairwiseDistinct C` and `C.length > maxCap p c d`, backed by
     the formally proved feedback-score constraints (`a < p`, `a + b ≤ p`,
     `¬(a = p - 1 ∧ b = 1)`, and `2p ≤ a + b + c`).
  3. `subsumed refIdx rawPi rawTau`: `refIdx < curIdx` (enforcing DAG acyclicity),
     `d ≤ d_ref`, and verified `(π, τ) ∈ S_p × S_c` mapping `C_ref` into `C`.
  4. `allGuessesCapBound`: `d = m + 1`, and for EVERY legal guess `g ∈ allCodes p c`,
     some feedback `sc` yields `(filterBucket C g sc).length > maxCap p c m`.
  5. `branchGuesses`: `d = m + 1`, explicitly refuting every `g ∈ allCodes p c` via:
     - `capLeaf sc` (`filterBucket` exceeds `maxCap p c m`),
     - `collisionPair i₁ i₂` (`m = 1`: two distinct secrets in `C \ {g}` share feedback),
     - `childRef sc refIdx rawPi rawTau` (`filterBucket` subsumes earlier node `refIdx`),
     - `orbitSym repIdx rawPi rawTau` (`γ = (π, τ)` maps `g_rep ↦ g` and maps
       `filterBucket C g_rep sc_rep` into `C`).
-/

import ABVerify.UpperChecker

namespace ABVerify

/-! ### 1. Formally Verified Valid Non-Winning Feedback Scores & `maxCap` -/

/-- Boolean predicate for achievable non-winning feedback `(a, b)` in `AB(p, c)`. -/
def isValidNonWinScore (p c : Nat) (sc : Score) : Bool :=
  let a := sc.1
  let b := sc.2
  decide (a < p) &&
  decide (a + b ≤ p) &&
  decide (¬ (a + 1 = p ∧ b = 1)) &&
  decide (2 * p ≤ a + b + c)

def natRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natRange n

theorem mem_natRange {k n : Nat} : k ∈ natRange n ↔ k < n := by
  induction n with
  | zero => simp [natRange]
  | succ n ih =>
    simp only [natRange, List.mem_cons, ih]
    omega

/-- All candidate `(a, b)` pairs in `{0..p} × {0..p}` passing `isValidNonWinScore p c`. -/
def validNonWinScores (p c : Nat) : List Score :=
  filterTrue (isValidNonWinScore p c)
    (flatMapList (fun a => (natRange (p + 1)).map (fun b => (a, b))) (natRange (p + 1)))

theorem countMatching_le_length {α : Type} (pred : α → Bool) (xs : List α) :
    countMatching pred xs ≤ xs.length := by
  induction xs with
  | nil => simp [countMatching]
  | cons x xs ih =>
    simp only [countMatching, List.length_cons]
    cases hpx : pred x <;> simp [hpx]
    · omega
    · omega

theorem inList_filterTrue {α : Type} [DecidableEq α] (pred : α → Bool)
    (xs : List α) (x : α) :
    inList x (filterTrue pred xs) = (pred x && inList x xs) := by
  cases hp : pred x <;> cases hm : inList x xs <;>
    cases hr : inList x (filterTrue pred xs) <;>
    simp_all [inList_eq_true_iff, inList_eq_false_iff, mem_filterTrue]

theorem filterTrue_comp {α : Type} (p q : α → Bool) (xs : List α) :
    filterTrue p (filterTrue q xs) = filterTrue (fun x => q x && p x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [filterTrue, hp, hq, ih]

theorem filterTrue_congr_of_pointwise_eq {α : Type}
    (p q : α → Bool) (xs : List α) (h : ∀ x, p x = q x) :
    filterTrue p xs = filterTrue q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxy := h x
    cases hp : p x <;> cases hq : q x <;> simp_all [filterTrue]

theorem filterTrue_length_of_all_true {α : Type} (pred : α → Bool) (xs : List α)
    (hall : ∀ x ∈ xs, pred x = true) :
    (filterTrue pred xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : pred x = true := hall x (List.Mem.head _)
    have htail : ∀ y ∈ xs, pred y = true := fun y hy => hall y (List.Mem.tail _ hy)
    simp [filterTrue, hx, ih htail]

/-- Impossibility of `(p - 1, 1)` feedback: if `gs` has pairwise distinct elements all
    appearing in `ss` (`gs.length = ss.length ≥ 1`), `exactMatches gs ss` cannot be `gs.length - 1`. -/
theorem no_one_mismatch_perm {α : Type} [DecidableEq α]
    (gs ss : List α) (hlen : gs.length = ss.length)
    (hpd : PairwiseDistinct gs) (hsub : ∀ z ∈ gs, z ∈ ss) :
    exactMatches gs ss + 1 ≠ gs.length := by
  induction gs generalizing ss with
  | nil =>
    simp [exactMatches]
  | cons x xs ih =>
    cases ss with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases hpd with
      | cons hne hpd_xs =>
        simp only [exactMatches, List.length_cons]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl]
          intro heq
          have heq' : exactMatches xs ys + 1 = xs.length := by omega
          have hsub' : ∀ z ∈ xs, z ∈ ys := by
            intro z hz
            have hmem := hsub z (List.Mem.tail _ hz)
            cases hmem with
            | head => exact absurd rfl (hne _ hz)
            | tail _ hm => exact hm
          exact ih ys hlen hpd_xs hsub' heq'
        · rw [if_neg hxy]
          intro heq
          have heq' : exactMatches xs ys = xs.length := by omega
          have hxs_eq : xs = ys := (exactMatches_eq_length_iff hlen).mp heq'
          subst hxs_eq
          have hx_mem : x ∈ y :: xs := hsub x (List.Mem.head _)
          cases hx_mem with
          | head => exact hxy rfl
          | tail _ hxxs => exact hne x hxxs rfl

theorem all_inList_of_countMatching_eq_length {α : Type} [DecidableEq α]
    {gs ss : List α} (h : countMatching (fun x => inList x ss) gs = gs.length) :
    ∀ x ∈ gs, x ∈ ss := by
  induction gs with
  | nil => intro _ hx; cases hx
  | cons z zs ih =>
    simp only [countMatching, List.length_cons] at h
    have hle := countMatching_le_length (fun x => inList x ss) zs
    cases hin : inList z ss
    · simp [hin] at h
      omega
    · simp [hin] at h
      intro x hx
      cases hx with
      | head => exact inList_eq_true_iff.mp hin
      | tail _ hxzs => exact ih (by omega) x hxzs

theorem inclusion_exclusion_lists {c : Nat} (gs ss : List (Symbol c))
    (hpd_g : PairwiseDistinct gs) (hpd_s : PairwiseDistinct ss) :
    gs.length + ss.length ≤ c + commonCount gs ss := by
  have hg_cnt := countMatching_inList_eq_length (distinct_finList c) hpd_g (fun y _ => mem_finList y)
  have hs_cnt := countMatching_inList_eq_length (distinct_finList c) hpd_s (fun y _ => mem_finList y)
  let inter := filterTrue (fun x => inList x ss) gs
  have hinter_pd : PairwiseDistinct inter := distinct_filterTrue _ hpd_g
  have hinter_cnt := countMatching_inList_eq_length (distinct_finList c) hinter_pd
    (fun y _ => mem_finList y)
  have hinter_len : inter.length = commonCount gs ss := by
    rw [length_filterTrue]
    rfl
  have hpointwise : ∀ u : List (Symbol c),
      countMatching (fun x => inList x gs) u + countMatching (fun x => inList x ss) u ≤
        u.length + countMatching (fun x => inList x inter) u := by
    intro u
    induction u with
    | nil => simp [countMatching]
    | cons x us ih =>
      simp only [countMatching, List.length_cons]
      have hinter : inList x inter = (inList x ss && inList x gs) := by
        simp [inter, inList_filterTrue]
      have h_ind :
          (if inList x gs = true then 1 else 0) +
              (if inList x ss = true then 1 else 0) ≤
            1 + (if inList x inter = true then 1 else 0) := by
        rw [hinter]
        cases hg : inList x gs <;> cases hs : inList x ss <;> simp [hg, hs]
      omega
  have hmain := hpointwise (finList c)
  rw [hg_cnt, hs_cnt, length_finList, hinter_cnt, hinter_len] at hmain
  exact hmain

/-- Every distinct pair `s ≠ g` in `Code p c` produces a score in `validNonWinScores p c`. -/
theorem feedback_mem_validNonWinScores {p c : Nat} {g s : Code p c} (hne : s ≠ g) :
    feedback g s ∈ validNonWinScores p c := by
  let a := (feedback g s).1
  let b := (feedback g s).2
  have hsum : a + b = commonCount g.syms s.syms := feedback_sum_eq_common g s
  have hle_p : a + b ≤ p := by
    rw [hsum]
    have h := countMatching_le_length (fun x => inList x s.syms) g.syms
    rwa [g.length_eq] at h
  have ha_lt_p : a < p := by
    apply Classical.byContradiction
    intro hge
    have ha_eq : exactMatches g.syms s.syms = g.syms.length := by
      have h1 : a ≤ p := by omega
      have h2 : a = p := by omega
      simpa [a, feedback, g.length_eq] using h2
    have hlen : g.syms.length = s.syms.length := by rw [g.length_eq, s.length_eq]
    exact hne (Code.ext ((exactMatches_eq_length_iff hlen).mp ha_eq)).symm
  have hno_pm1 : ¬ (a + 1 = p ∧ b = 1) := by
    intro ⟨hap, hb1⟩
    have hcomm_p : countMatching (fun x => inList x s.syms) g.syms = g.syms.length := by
      have h1 : commonCount g.syms s.syms = p := by omega
      simpa [commonCount, g.length_eq] using h1
    have hsub := all_inList_of_countMatching_eq_length hcomm_p
    have hlen : g.syms.length = s.syms.length := by rw [g.length_eq, s.length_eq]
    have hex : exactMatches g.syms s.syms + 1 = g.syms.length := by
      simpa [a, feedback, g.length_eq] using hap
    exact no_one_mismatch_perm g.syms s.syms hlen g.distinct hsub hex
  have hie : 2 * p ≤ a + b + c := by
    have h := inclusion_exclusion_lists g.syms s.syms g.distinct s.distinct
    rw [g.length_eq, s.length_eq, ← hsum] at h
    omega
  simp only [validNonWinScores]
  refine mem_filterTrue.mpr ⟨?_, ?_⟩
  · rw [mem_flatMapList]
    refine ⟨a, mem_natRange.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨b, mem_natRange.mpr (by omega), Prod.eta (feedback g s)⟩
  · simp only [isValidNonWinScore, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨ha_lt_p, hle_p⟩, hno_pm1⟩, hie⟩

/-- Maximum number of distinct secrets solvable within `d` guesses in `AB(p, c)`. -/
def maxCap (p c : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + (validNonWinScores p c).length * maxCap p c d

/-! ### Pigeonhole / Tree-Capacity Proof for `maxCap` -/

def sumMap {β : Type} (f : β → Nat) : List β → Nat
  | [] => 0
  | b :: bs => f b + sumMap f bs

theorem sumMap_add {β : Type} (f₁ f₂ : β → Nat) (bs : List β) :
    sumMap (fun b => f₁ b + f₂ b) bs = sumMap f₁ bs + sumMap f₂ bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [sumMap, ih]
    omega

theorem one_le_sumMap_indicator {β : Type} [DecidableEq β] {y : β} {bs : List β}
    (hy : y ∈ bs) :
    1 ≤ sumMap (fun b => if y = b then 1 else 0) bs := by
  induction bs with
  | nil => cases hy
  | cons b bs ih =>
    simp only [sumMap]
    by_cases hyb : y = b
    · subst hyb; simp
    · cases hy with
      | head => exact absurd rfl hyb
      | tail _ hm =>
        have h := ih hm
        simp [hyb]; omega

theorem length_le_sumMap_buckets {α β : Type} [DecidableEq β]
    (f : α → β) (xs : List α) (bs : List β)
    (hmem : ∀ x ∈ xs, f x ∈ bs) :
    xs.length ≤ sumMap (fun b => countMatching (fun x => decide (f x = b)) xs) bs := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    have hx : f x ∈ bs := hmem x (List.Mem.head _)
    have hxs : ∀ z ∈ xs, f z ∈ bs := fun z hz => hmem z (List.Mem.tail _ hz)
    have hrec := ih hxs
    have hfun : (fun b => countMatching (fun z => decide (f z = b)) (x :: xs)) =
        (fun b => (if f x = b then 1 else 0) + countMatching (fun z => decide (f z = b)) xs) := by
      funext b
      simp only [countMatching]
      by_cases hxb : f x = b <;> simp [hxb]
    rw [hfun, sumMap_add]
    have h1 := one_le_sumMap_indicator hx
    simp only [List.length_cons]
    omega

theorem sumMap_le_mul {β : Type} (f : β → Nat) (bs : List β) (K : Nat)
    (hle : ∀ b ∈ bs, f b ≤ K) :
    sumMap f bs ≤ bs.length * K := by
  induction bs with
  | nil => simp [sumMap]
  | cons b bs ih =>
    simp only [sumMap, List.length_cons]
    have hb : f b ≤ K := hle b (List.Mem.head _)
    have hbs : ∀ z ∈ bs, f z ≤ K := fun z hz => hle z (List.Mem.tail _ hz)
    have hrec := ih hbs
    rw [Nat.succ_mul]
    omega

theorem length_le_one_plus_neq {α : Type} [DecidableEq α] (g : α) (C : List α)
    (hpd : PairwiseDistinct C) :
    C.length ≤ 1 + (filterTrue (fun s => decide (s ≠ g)) C).length := by
  induction hpd with
  | nil => simp [filterTrue]
  | @cons x xs hne _ ih =>
    simp only [List.length_cons, filterTrue]
    by_cases hxg : x = g
    · subst hxg
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      have hall_ne : (filterTrue (fun s => decide (s ≠ x)) xs).length = xs.length :=
        filterTrue_length_of_all_true (fun s => decide (s ≠ x)) xs
          (fun y hy => decide_eq_true ((hne y hy).symm))
      rw [hall_ne]
      omega
    · have hxne : decide (x ≠ g) = true := decide_eq_true hxg
      simp only [filterTrue, hxne, if_true, List.length_cons]
      omega

/-- **Capacity Soundness Theorem**:
    Any duplicate-free candidate list `C` solvable in `d` guesses has `C.length ≤ maxCap p c d`. -/
theorem solvableSet_length_le_maxCap {p c : Nat} {C : List (Code p c)} {d : Nat}
    (hpd : PairwiseDistinct C) (hsol : SolvableSet C d) :
    C.length ≤ maxCap p c d := by
  induction d generalizing C with
  | zero =>
    cases C with
    | nil => simp [maxCap]
    | cons s _ =>
      let ⟨σ, hσ⟩ := hsol
      exact False.elim (hσ s (List.Mem.head _))
  | succ m ih =>
    let ⟨σ, hσ⟩ := hsol
    let g := σ []
    let C' := filterTrue (fun s => decide (s ≠ g)) C
    have hC_le : C.length ≤ 1 + C'.length := length_le_one_plus_neq g C hpd
    have hmem_scores : ∀ s ∈ C', feedback g s ∈ validNonWinScores p c := by
      intro s hs
      have hne : s ≠ g := by
        have h := (mem_filterTrue.mp hs).2
        simpa using h
      exact feedback_mem_validNonWinScores hne
    have hpig := length_le_sumMap_buckets (feedback g) C' (validNonWinScores p c) hmem_scores
    have hbucket_bound : ∀ sc ∈ validNonWinScores p c,
        countMatching (fun s => decide (feedback g s = sc)) C' ≤ maxCap p c m := by
      intro sc _
      have heq_len : countMatching (fun s => decide (feedback g s = sc)) C' =
          (filterBucket C g sc).length := by
        calc
          countMatching (fun s => decide (feedback g s = sc)) C' =
              (filterTrue (fun s => decide (feedback g s = sc)) C').length :=
            (length_filterTrue _ _).symm
          _ = (filterBucket C g sc).length := by
            apply congrArg List.length
            dsimp only [C', filterBucket]
            exact filterTrue_comp _ _ _
      rw [heq_len]
      have hpd_b : PairwiseDistinct (filterBucket C g sc) := distinct_filterTrue _ hpd
      have hsol_b : SolvableSet (filterBucket C g sc) m := by
        apply Classical.byContradiction
        intro hunsol
        exact refute_first_guess hunsol σ rfl hσ
      exact ih hpd_b hsol_b
    have hmul := sumMap_le_mul _ (validNonWinScores p c) (maxCap p c m) hbucket_bound
    simp only [maxCap]
    omega

theorem unsolvable_of_gt_maxCap {p c : Nat} {C : List (Code p c)} {d : Nat}
    (hpd : PairwiseDistinct C) (hgt : maxCap p c d < C.length) :
    ¬ SolvableSet C d := by
  intro hsol
  have hle := solvableSet_length_le_maxCap hpd hsol
  omega

/-! ### History-Indexed Capacity Soundness -/

/-- A strategy solves candidate set `C` within `d` further guesses, starting after history `h`. -/
def ContextualSolvableSet {p c : Nat} (h : History p c)
    (C : List (Code p c)) (d : Nat) : Prop :=
  ∃ σ : Strategy p c, ∀ s ∈ C, solvesFrom σ s h d

/-- Propositional compatibility of a secret with all feedbacks in a history. -/
def compatibleWithHistory {p c : Nat} (h : History p c) (s : Code p c) : Prop :=
  ∀ e ∈ h, feedback e.1 s = e.2

/-- Executable compatibility test for a secret against a finite history. -/
def historyCompatibleB {p c : Nat} (h : History p c) (s : Code p c) : Bool :=
  match h with
  | [] => true
  | (g, sc) :: rest => decide (feedback g s = sc) && historyCompatibleB rest s

theorem historyCompatibleB_eq_true {p c : Nat} {h : History p c} {s : Code p c}
    (hcompat : compatibleWithHistory h s) : historyCompatibleB h s = true := by
  induction h with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | mk g sc =>
      have hhead : feedback g s = sc := hcompat (g, sc) (List.Mem.head _)
      have hrest : compatibleWithHistory rest s := by
        intro e he
        exact hcompat e (List.Mem.tail _ he)
      simp [historyCompatibleB, hhead, ih hrest]

/-- The executable history test is equivalent to propositional compatibility. -/
theorem historyCompatibleB_eq_true_iff {p c : Nat} {h : History p c} {s : Code p c} :
    historyCompatibleB h s = true ↔ compatibleWithHistory h s := by
  induction h with
  | nil => simp [historyCompatibleB, compatibleWithHistory]
  | cons entry rest ih =>
    cases entry with
    | mk g sc =>
      simp only [historyCompatibleB, Bool.and_eq_true, decide_eq_true_eq,
        compatibleWithHistory, List.mem_cons]
      constructor
      · intro ⟨hhead, hrest⟩ e he
        rcases he with he | he
        · cases he
          exact hhead
        · exact ih.mp hrest e he
      · intro hcompat
        constructor
        · exact hcompat (g, sc) (Or.inl rfl)
        · apply ih.mpr
          intro e he
          exact hcompat e (Or.inr he)

/-- The exact candidate set represented by a history, obtained by filtering all legal codes. -/
def contextualCandidateSet {p c : Nat} (h : History p c) : List (Code p c) :=
  filterTrue (historyCompatibleB h) (allCodes p c)

theorem mem_contextualCandidateSet_iff {p c : Nat} {h : History p c} {s : Code p c} :
    s ∈ contextualCandidateSet h ↔ compatibleWithHistory h s := by
  rw [contextualCandidateSet, mem_filterTrue]
  constructor
  · intro ⟨_, hb⟩
    exact historyCompatibleB_eq_true_iff.mp hb
  · intro hcompat
    exact ⟨mem_allCodes s, historyCompatibleB_eq_true hcompat⟩

theorem compatibleWithHistory_append_single {p c : Nat} {h : History p c}
    {g s : Code p c} {sc : Score} :
    compatibleWithHistory (h ++ [(g, sc)]) s ↔
      compatibleWithHistory h s ∧ feedback g s = sc := by
  constructor
  · intro hcompat
    refine ⟨?_, hcompat (g, sc) (by simp)⟩
    intro e he
    exact hcompat e (List.mem_append_left _ he)
  · rintro ⟨hprev, hlast⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact hprev e he
    · have he' : e = (g, sc) := List.mem_singleton.mp he
      subst e
      exact hlast

theorem mem_contextualCandidateSet_append_iff {p c : Nat} {h : History p c}
    {g s : Code p c} {sc : Score} :
    s ∈ contextualCandidateSet (h ++ [(g, sc)]) ↔
      compatibleWithHistory h s ∧ feedback g s = sc := by
  rw [mem_contextualCandidateSet_iff, compatibleWithHistory_append_single]

/-- A nonterminal history extension is exactly its feedback bucket (the terminal guess is excluded). -/
theorem mem_contextualCandidateSet_append_iff_filterBucket {p c : Nat}
    {h : History p c} {g s : Code p c} {sc : Score}
    (hsc : sc ≠ (p, 0)) :
    s ∈ contextualCandidateSet (h ++ [(g, sc)]) ↔
      s ∈ filterBucket (contextualCandidateSet h) g sc := by
  change s ∈ contextualCandidateSet (h ++ [(g, sc)]) ↔
    s ∈ filterTrue (fun x => decide (x ≠ g) && decide (feedback g x = sc))
      (contextualCandidateSet h)
  rw [mem_contextualCandidateSet_append_iff, mem_filterTrue]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hcompat, hfb⟩
    refine ⟨mem_contextualCandidateSet_iff.mpr hcompat, ?_, hfb⟩
    intro hsg
    subst s
    apply hsc
    calc
      sc = feedback g g := hfb.symm
      _ = (p, 0) := (feedback_eq_win_iff).mpr rfl
  · rintro ⟨hmem, hne, hfb⟩
    exact ⟨mem_contextualCandidateSet_iff.mp hmem, hfb⟩

theorem contextualCandidateSet_append_eq_filterBucket {p c : Nat}
    {h : History p c} {g : Code p c} {sc : Score}
    (hsc : sc ≠ (p, 0)) :
    contextualCandidateSet (h ++ [(g, sc)]) =
      filterBucket (contextualCandidateSet h) g sc := by
  unfold contextualCandidateSet filterBucket
  rw [filterTrue_comp]
  apply filterTrue_congr_of_pointwise_eq
  intro s
  have hiff :
      historyCompatibleB (h ++ [(g, sc)]) s = true ↔
        (historyCompatibleB h s &&
          (decide (s ≠ g) && decide (feedback g s = sc))) = true := by
    rw [historyCompatibleB_eq_true_iff, compatibleWithHistory_append_single]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hcompat, hfb⟩
      refine ⟨historyCompatibleB_eq_true hcompat, ?_, hfb⟩
      intro hsg
      subst s
      apply hsc
      calc
        sc = feedback g g := hfb.symm
        _ = (p, 0) := (feedback_eq_win_iff).mpr rfl
    · rintro ⟨hcompatB, hne, hfb⟩
      exact ⟨historyCompatibleB_eq_true_iff.mp hcompatB, hfb⟩
  cases hleft : historyCompatibleB (h ++ [(g, sc)]) s <;>
    cases hright :
      (historyCompatibleB h s &&
        (decide (s ≠ g) && decide (feedback g s = sc))) <;>
    simp_all

/-- A symmetry fixing a history preserves which secrets are compatible with it. -/
theorem compatibleWithHistory_applySym_iff_of_fixedHistory {p c : Nat}
    (γ : GameSym p c) {h : History p c} {s : Code p c}
    (hfixed : mapHistorySym γ h = h) :
    compatibleWithHistory h (applySym γ s) ↔ compatibleWithHistory h s := by
  constructor
  · intro hcompat e he
    have hmem : (applySym γ e.1, e.2) ∈ h := by
      rw [← hfixed]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    have hfb := hcompat (applySym γ e.1, e.2) hmem
    rw [feedback_applySym] at hfb
    exact hfb
  · intro hcompat e he
    have heMap : e ∈ mapHistorySym γ h := by
      rw [hfixed]
      exact he
    rcases List.mem_map.mp heMap with ⟨entry, hentry, heq⟩
    cases entry with
    | mk ge sc =>
      have hfb := hcompat (ge, sc) hentry
      have hfbSym := feedback_applySym γ ge s
      rw [hfb] at hfbSym
      cases heq
      exact hfbSym

/-- Compatibility is preserved when both the history and secret are transformed. -/
theorem compatibleWithHistory_mapHistorySym_applySym_iff {p c : Nat}
    (γ : GameSym p c) {h : History p c} {s : Code p c} :
    compatibleWithHistory (mapHistorySym γ h) (applySym γ s) ↔
      compatibleWithHistory h s := by
  constructor
  · intro hcompat e he
    have hmem : (applySym γ e.1, e.2) ∈ mapHistorySym γ h :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have hfb := hcompat (applySym γ e.1, e.2) hmem
    simpa only [feedback_applySym] using hfb
  · intro hcompat e he
    rcases List.mem_map.mp he with ⟨entry, hentry, heq⟩
    cases entry with
    | mk ge sc =>
      have hfb := hcompat (ge, sc) hentry
      have hfbSym : feedback (applySym γ ge) (applySym γ s) = sc := by
        rw [feedback_applySym, hfb]
      subst e
      exact hfbSym

/-- The executable compatibility test is unchanged by transforming both inputs. -/
theorem historyCompatibleB_mapHistorySym_applySym {p c : Nat}
    (γ : GameSym p c) {h : History p c} {s : Code p c} :
    historyCompatibleB (mapHistorySym γ h) (applySym γ s) = historyCompatibleB h s := by
  have hiff :
      historyCompatibleB (mapHistorySym γ h) (applySym γ s) = true ↔
        historyCompatibleB h s = true := by
    simpa only [historyCompatibleB_eq_true_iff] using
      (compatibleWithHistory_mapHistorySym_applySym_iff γ (h := h) (s := s))
  cases hl : historyCompatibleB (mapHistorySym γ h) (applySym γ s) with
  | false =>
    cases hr : historyCompatibleB h s with
    | false => rfl
    | true =>
      have hbad := hiff.mpr hr
      rw [hl] at hbad
      cases hbad
  | true =>
    cases hr : historyCompatibleB h s with
    | false =>
      have hbad := hiff.mp hl
      rw [hr] at hbad
      cases hbad
    | true => rfl

/-- Monotonicity of a sum over a list under a pointwise bound. -/
theorem sumMap_le_of_pointwise {β : Type} (f g : β → Nat) (bs : List β)
    (hle : ∀ b ∈ bs, f b ≤ g b) :
    sumMap f bs ≤ sumMap g bs := by
  induction bs with
  | nil => simp [sumMap]
  | cons b bs ih =>
    simp only [sumMap]
    have hb : f b ≤ g b := hle b (List.Mem.head _)
    have htail : sumMap f bs ≤ sumMap g bs :=
      ih (fun x hx => hle x (List.Mem.tail _ hx))
    omega

/--
History-indexed capacity soundness. `responses h g` may be a tighter, history-sensitive
list of feedbacks than the global score universe. If it contains every non-winning feedback
that can arise from a candidate consistent with `h`, and `cap` satisfies the one-step
recurrence for every guess, then any duplicate-free solvable candidate set is bounded by `cap`.

This separates the mathematical soundness argument from the finite capacity table/checker
that will be used to replay a concrete lower-bound certificate.
-/
theorem contextualSolvableSet_length_le
    {p c : Nat}
    {responses : History p c → Code p c → List Score}
    {cap : History p c → Nat → Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hcomplete : ∀ h₀ g s, compatibleWithHistory h₀ s → s ≠ g →
      feedback g s ∈ responses h₀ g)
    (hcap : ∀ h d g,
      (if historyCompatibleB h g then 1 else 0) +
        sumMap (fun sc => cap (h ++ [(g, sc)]) d) (responses h g) ≤ cap h (d + 1))
    (hconsistent : ∀ s ∈ C, compatibleWithHistory h s)
    (hpd : PairwiseDistinct C)
    (hsol : ContextualSolvableSet h C d) :
    C.length ≤ cap h d := by
  induction d generalizing h C with
  | zero =>
    cases C with
    | nil => simp
    | cons s _ =>
      obtain ⟨σ, hσ⟩ := hsol
      exact False.elim (hσ s (List.Mem.head _))
  | succ m ih =>
    obtain ⟨σ, hσ⟩ := hsol
    let g := σ h
    let C' := filterTrue (fun s => decide (s ≠ g)) C
    have hC_le : C.length ≤
        (if historyCompatibleB h g then 1 else 0) + C'.length := by
      by_cases hwin : compatibleWithHistory h g
      · have hwinB := historyCompatibleB_eq_true hwin
        simpa [hwinB, C'] using length_le_one_plus_neq g C hpd
      · have hneq : ∀ s ∈ C, s ≠ g := by
          intro s hs heq
          subst s
          exact hwin (hconsistent g hs)
        have hwinB : historyCompatibleB h g = false := by
          cases hb : historyCompatibleB h g with
          | false => rfl
          | true => exact False.elim (hwin (historyCompatibleB_eq_true_iff.mp hb))
        have hlen : C'.length = C.length :=
          filterTrue_length_of_all_true (fun s => decide (s ≠ g)) C
            (fun s hs => decide_eq_true (hneq s hs))
        simp [hwinB, hlen]
    have hmem_scores : ∀ s ∈ C', feedback g s ∈ responses h g := by
      intro s hs
      have hmem := mem_filterTrue.mp hs
      have hne : s ≠ g := by
        have h := hmem.2
        simpa using h
      exact hcomplete h g s (hconsistent s hmem.1) hne
    have hpig := length_le_sumMap_buckets (feedback g) C' (responses h g) hmem_scores
    have hbucket_bound : ∀ sc ∈ responses h g,
        countMatching (fun s => decide (feedback g s = sc)) C' ≤
          cap (h ++ [(g, sc)]) m := by
      intro sc _
      have heq_len : countMatching (fun s => decide (feedback g s = sc)) C' =
          (filterBucket C g sc).length := by
        calc
          countMatching (fun s => decide (feedback g s = sc)) C' =
              (filterTrue (fun s => decide (feedback g s = sc)) C').length :=
            (length_filterTrue _ _).symm
          _ = (filterBucket C g sc).length := by
            apply congrArg List.length
            dsimp only [C', filterBucket]
            exact filterTrue_comp _ _ _
      rw [heq_len]
      have hpd_b : PairwiseDistinct (filterBucket C g sc) := distinct_filterTrue _ hpd
      have hconsistent_b : ∀ s ∈ filterBucket C g sc,
          compatibleWithHistory (h ++ [(g, sc)]) s := by
        intro s hs
        have hmem := mem_filterTrue.mp hs
        have hcond := hmem.2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact hconsistent s hmem.1 e he
        · rcases he with rfl
          exact hcond.2
      have hsol_b : ContextualSolvableSet (h ++ [(g, sc)]) (filterBucket C g sc) m := by
        refine ⟨σ, ?_⟩
        intro s hs
        have hmem := mem_filterTrue.mp hs
        have hcond := hmem.2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hstep := hσ s hmem.1
        simp only [solvesFrom] at hstep
        change g = s ∨ solvesFrom σ s (h ++ [(g, feedback g s)]) m at hstep
        rcases hstep with heq | hrest
        · exact False.elim (hcond.1 heq.symm)
        · rw [hcond.2] at hrest
          exact hrest
      exact ih hconsistent_b hpd_b hsol_b
    have hsum := sumMap_le_of_pointwise
      (fun sc => countMatching (fun s => decide (feedback g s = sc)) C')
      (fun sc => cap (h ++ [(g, sc)]) m) (responses h g) hbucket_bound
    calc
      C.length ≤ (if historyCompatibleB h g then 1 else 0) + C'.length := hC_le
      _ ≤ (if historyCompatibleB h g then 1 else 0) + sumMap (fun sc => countMatching
          (fun s => decide (feedback g s = sc)) C') (responses h g) :=
        Nat.add_le_add_left hpig _
      _ ≤ (if historyCompatibleB h g then 1 else 0) +
          sumMap (fun sc => cap (h ++ [(g, sc)]) m) (responses h g) :=
        Nat.add_le_add_left hsum _
      _ ≤ cap h (m + 1) := hcap h m g

/-! ### 2. Lower-Bound Certificate Data Types and Executable Checker -/

/-- Justification for why a single representative guess `g` fails at node `(C, m + 1)`. -/
inductive RawGuessReason where
  | capLeaf (sc : Score)
  | collisionPair (i₁ i₂ : Nat)
  | childRef (sc : Score) (refIdx : Nat) (rawPi rawTau : List Nat)
  deriving Repr

/-- Per-guess entry in `branchGuesses`: either direct refutation or orbit symmetry to a rep. -/
inductive RawGuessEntry where
  | direct (rawGuess : List Nat) (reason : RawGuessReason)
  | orbitSym (rawGuess : List Nat) (repIdx : Nat) (rawPi rawTau : List Nat)
  deriving Repr

/-- Node-level impossibility rule in the lower-bound DAG. -/
inductive RawLowerRule where
  | emptyDepth
  | capBound
  | subsumed (refIdx : Nat) (rawPi rawTau : List Nat)
  | allGuessesCapBound
  | branchGuesses (reps : List (List Nat × Score × RawGuessReason))
      (entries : List RawGuessEntry)
  deriving Repr

/-- Raw node in a lower-bound refutation DAG.
    If `useAllCodes = true`, the candidate set is `allCodes p c` directly. -/
structure RawLowerNode where
  depth : Nat
  useAllCodes : Bool
  rawCandidates : List (List Nat)
  rule : RawLowerRule
  deriving Repr

/-- Complete raw lower-bound certificate. The root node is at `rootIdx`. -/
structure RawLowerCert where
  rootIdx : Nat
  nodes : List RawLowerNode
  deriving Repr

/-- Parse a list of raw candidate codes and verify `PairwiseDistinct`. -/
def parseCandidateList (p c : Nat) : List (List Nat) → Option (List (Code p c))
  | [] => some []
  | raw :: rest =>
    match parseCode p c raw, parseCandidateList p c rest with
    | some s, some tail => some (s :: tail)
    | _, _ => none

def decodeNodeCandidates (p c : Nat) (node : RawLowerNode) :
    Option { C : List (Code p c) // PairwiseDistinct C } :=
  if node.useAllCodes then
    some ⟨allCodes p c, distinct_allCodes p c⟩
  else
    match parseCandidateList p c node.rawCandidates with
    | none => none
    | some C =>
      if hpd : checkDistinct C = true then
        some ⟨C, checkDistinct_eq_true_iff.mp hpd⟩
      else none

/-- Verified lower-bound node stored in the prefix of already-proved DAG nodes. -/
structure VerifiedLowerNode (p c : Nat) where
  depth : Nat
  cands : List (Code p c)
  distinct : PairwiseDistinct cands

def anyBool {α : Type} (pred : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => pred x || anyBool pred xs

theorem anyBool_eq_true_iff {α : Type} {pred : α → Bool} {xs : List α} :
    anyBool pred xs = true ↔ ∃ x ∈ xs, pred x = true := by
  induction xs with
  | nil => simp [anyBool]
  | cons x xs ih =>
    simp only [anyBool, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hx => exact ⟨x, Or.inl rfl, hx⟩
      | inr hr =>
        let ⟨z, hz, hpz⟩ := hr
        exact ⟨z, Or.inr hz, hpz⟩
    · intro ⟨z, hz, hpz⟩
      cases hz with
      | inl heq => subst heq; exact Or.inl hpz
      | inr hm => exact Or.inr ⟨z, hm, hpz⟩

/-- Per-secret executable test for a consistent, non-winning feedback witness. -/
def contextualResponseWitnessB {p c : Nat} (h : History p c) (g s : Code p c)
    (sc : Score) : Bool :=
  historyCompatibleB h s && decide (s ≠ g) && decide (feedback g s = sc)

theorem contextualResponseWitnessB_eq_true_iff {p c : Nat} {h : History p c}
    {g s : Code p c} {sc : Score} :
    contextualResponseWitnessB h g s sc = true ↔
      compatibleWithHistory h s ∧ s ≠ g ∧ feedback g s = sc := by
  simp only [contextualResponseWitnessB, Bool.and_eq_true, decide_eq_true_eq,
    historyCompatibleB_eq_true_iff]
  constructor
  · rintro ⟨⟨hcompat, hne⟩, hfb⟩
    exact ⟨hcompat, hne, hfb⟩
  · rintro ⟨hcompat, hne, hfb⟩
    exact ⟨⟨hcompat, hne⟩, hfb⟩

/-- True exactly when some fully enumerated secret is consistent with `h`, differs from `g`,
and produces score `sc` for guess `g`. -/
def contextualResponsePossibleB {p c : Nat} (h : History p c) (g : Code p c)
    (sc : Score) : Bool :=
  anyBool (fun s => contextualResponseWitnessB h g s sc) (allCodes p c)

theorem contextualResponsePossibleB_eq_true_iff {p c : Nat} {h : History p c}
    {g : Code p c} {sc : Score} :
    contextualResponsePossibleB h g sc = true ↔
      ∃ s ∈ allCodes p c, compatibleWithHistory h s ∧ s ≠ g ∧ feedback g s = sc := by
  rw [contextualResponsePossibleB, anyBool_eq_true_iff]
  constructor
  · rintro ⟨s, hs, htest⟩
    exact ⟨s, hs, contextualResponseWitnessB_eq_true_iff.mp htest⟩
  · rintro ⟨s, hs, hcompat, hne, hfb⟩
    exact ⟨s, hs, contextualResponseWitnessB_eq_true_iff.mpr ⟨hcompat, hne, hfb⟩⟩

/-- Non-winning score list filtered by the exact history-compatible response test. -/
def contextualResponseScores {p c : Nat} (h : History p c) (g : Code p c) : List Score :=
  filterTrue (contextualResponsePossibleB h g) (validNonWinScores p c)

/-- A symmetry fixing the history preserves the set of possible responses to a guess. -/
theorem contextualResponsePossibleB_applySym_of_fixedHistory {p c : Nat}
    (γ : GameSym p c) {h : History p c} {g : Code p c} {sc : Score}
    (hfixed : mapHistorySym γ h = h) :
    contextualResponsePossibleB h (applySym γ g) sc = contextualResponsePossibleB h g sc := by
  have hiff :
      contextualResponsePossibleB h (applySym γ g) sc = true ↔
        contextualResponsePossibleB h g sc = true := by
    simp only [contextualResponsePossibleB_eq_true_iff]
    constructor
    · rintro ⟨s, _, hcompat, hne, hfb⟩
      refine ⟨applySym γ.symm s, mem_allCodes _, ?_, ?_, ?_⟩
      · exact (compatibleWithHistory_applySym_iff_of_fixedHistory γ
          (hfixed := hfixed) (s := applySym γ.symm s)).mp
          (by simpa only [applySym_symm_right] using hcompat)
      · intro he
        apply hne
        have he' := congrArg (applySym γ) he
        simpa only [applySym_symm_right] using he'
      · have hfbSym : feedback (applySym γ g) s =
            feedback g (applySym γ.symm s) := by
          simpa only [applySym_symm_right] using
            (feedback_applySym γ g (applySym γ.symm s))
        exact hfbSym.symm.trans hfb
    · rintro ⟨s, _, hcompat, hne, hfb⟩
      refine ⟨applySym γ s, mem_allCodes _, ?_, ?_, ?_⟩
      · exact (compatibleWithHistory_applySym_iff_of_fixedHistory γ
          (hfixed := hfixed) (s := s)).mpr hcompat
      · intro he
        exact hne (applySym_inj γ he)
      · calc
          feedback (applySym γ g) (applySym γ s) = feedback g s :=
            feedback_applySym γ g s
          _ = sc := hfb
  cases hleft : contextualResponsePossibleB h (applySym γ g) sc with
  | false =>
    cases hright : contextualResponsePossibleB h g sc with
    | false => rfl
    | true =>
      have hbad := hiff.mpr hright
      rw [hleft] at hbad
      cases hbad
  | true =>
    cases hright : contextualResponsePossibleB h g sc with
    | false =>
      have hbad := hiff.mp hleft
      rw [hright] at hbad
      cases hbad
    | true => rfl

/-- The complete ordered list of possible nonterminal responses is invariant under such a symmetry. -/
theorem contextualResponseScores_applySym_of_fixedHistory {p c : Nat}
    (γ : GameSym p c) {h : History p c} {g : Code p c}
    (hfixed : mapHistorySym γ h = h) :
    contextualResponseScores h (applySym γ g) = contextualResponseScores h g := by
  unfold contextualResponseScores
  induction validNonWinScores p c with
  | nil => rfl
  | cons sc scores ih =>
    simp only [filterTrue]
    rw [contextualResponsePossibleB_applySym_of_fixedHistory γ
      (hfixed := hfixed) (g := g) (sc := sc)]
    exact congrArg (fun xs => if contextualResponsePossibleB h g sc then sc :: xs else xs) ih

/-- A response is possible exactly when its symmetry-transformed response is possible. -/
theorem contextualResponsePossibleB_mapHistorySym_applySym {p c : Nat}
    (γ : GameSym p c) {h : History p c} {g : Code p c} {sc : Score} :
    contextualResponsePossibleB (mapHistorySym γ h) (applySym γ g) sc =
      contextualResponsePossibleB h g sc := by
  have hiff :
      contextualResponsePossibleB (mapHistorySym γ h) (applySym γ g) sc = true ↔
        contextualResponsePossibleB h g sc = true := by
    simp only [contextualResponsePossibleB_eq_true_iff]
    constructor
    · rintro ⟨s, _, hcompat, hne, hfb⟩
      refine ⟨applySym γ.symm s, mem_allCodes _, ?_, ?_, ?_⟩
      · exact (compatibleWithHistory_mapHistorySym_applySym_iff γ
          (h := h) (s := applySym γ.symm s)).mp
          (by simpa only [applySym_symm_right] using hcompat)
      · intro he
        apply hne
        have he' := congrArg (applySym γ) he
        simpa only [applySym_symm_right] using he'
      · have hfbSym : feedback (applySym γ g) s =
            feedback g (applySym γ.symm s) := by
          simpa only [applySym_symm_right] using
            (feedback_applySym γ g (applySym γ.symm s))
        exact hfbSym.symm.trans hfb
    · rintro ⟨s, _, hcompat, hne, hfb⟩
      refine ⟨applySym γ s, mem_allCodes _, ?_, ?_, ?_⟩
      · exact (compatibleWithHistory_mapHistorySym_applySym_iff γ
          (h := h) (s := s)).mpr hcompat
      · intro he
        exact hne (applySym_inj γ he)
      · calc
          feedback (applySym γ g) (applySym γ s) = feedback g s :=
            feedback_applySym γ g s
          _ = sc := hfb
  cases hl : contextualResponsePossibleB (mapHistorySym γ h) (applySym γ g) sc with
  | false =>
    cases hr : contextualResponsePossibleB h g sc with
    | false => rfl
    | true =>
      have hbad := hiff.mpr hr
      rw [hl] at hbad
      cases hbad
  | true =>
    cases hr : contextualResponsePossibleB h g sc with
    | false =>
      have hbad := hiff.mp hl
      rw [hr] at hbad
      cases hbad
    | true => rfl

/-- The ordered list of possible nonterminal responses transforms equivariantly. -/
theorem contextualResponseScores_mapHistorySym_applySym {p c : Nat}
    (γ : GameSym p c) (h : History p c) (g : Code p c) :
    contextualResponseScores (mapHistorySym γ h) (applySym γ g) =
      contextualResponseScores h g := by
  unfold contextualResponseScores
  induction validNonWinScores p c with
  | nil => rfl
  | cons sc scores ih =>
    simp only [filterTrue]
    rw [contextualResponsePossibleB_mapHistorySym_applySym γ]
    exact congrArg (fun xs => if contextualResponsePossibleB h g sc then sc :: xs else xs) ih

theorem mem_contextualResponseScores_iff {p c : Nat} {h : History p c}
    {g : Code p c} {sc : Score} :
    sc ∈ contextualResponseScores h g ↔
      sc ∈ validNonWinScores p c ∧
        ∃ s ∈ allCodes p c, compatibleWithHistory h s ∧ s ≠ g ∧ feedback g s = sc := by
  constructor
  · intro hmem
    have hm := mem_filterTrue.mp hmem
    exact ⟨hm.1, contextualResponsePossibleB_eq_true_iff.mp hm.2⟩
  · rintro ⟨hvalid, hwitness⟩
    exact mem_filterTrue.mpr ⟨hvalid, contextualResponsePossibleB_eq_true_iff.mpr hwitness⟩

theorem mem_contextualResponseScores_iff_candidateSet {p c : Nat} {h : History p c}
    {g : Code p c} {sc : Score} :
    sc ∈ contextualResponseScores h g ↔
      sc ∈ validNonWinScores p c ∧
        ∃ s ∈ contextualCandidateSet h, s ≠ g ∧ feedback g s = sc := by
  rw [mem_contextualResponseScores_iff]
  constructor
  · rintro ⟨hvalid, s, hs, hcompat, hne, hfb⟩
    exact ⟨hvalid, s, mem_contextualCandidateSet_iff.mpr hcompat, hne, hfb⟩
  · rintro ⟨hvalid, s, hs, hne, hfb⟩
    exact ⟨hvalid, s, mem_allCodes s, mem_contextualCandidateSet_iff.mp hs, hne, hfb⟩

theorem contextualResponseScores_complete {p c : Nat} {h : History p c}
    {g s : Code p c} (hcompat : compatibleWithHistory h s) (hne : s ≠ g) :
    feedback g s ∈ contextualResponseScores h g := by
  have hvalid := feedback_mem_validNonWinScores hne
  have hpossible : contextualResponsePossibleB h g (feedback g s) = true := by
    apply contextualResponsePossibleB_eq_true_iff.mpr
    exact ⟨s, mem_allCodes s, hcompat, hne, rfl⟩
  unfold contextualResponseScores
  exact mem_filterTrue.mpr ⟨hvalid, hpossible⟩

/-- Capacity soundness specialized to the executable history-compatible response oracle. -/
theorem contextualSolvableSet_length_le_of_contextualResponseScores
    {p c : Nat} {cap : History p c → Nat → Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hcap : ∀ h₀ d₀ g,
      (if historyCompatibleB h₀ g then 1 else 0) +
        sumMap (fun sc => cap (h₀ ++ [(g, sc)]) d₀)
        (contextualResponseScores h₀ g) ≤ cap h₀ (d₀ + 1))
    (hconsistent : ∀ s ∈ C, compatibleWithHistory h s)
    (hpd : PairwiseDistinct C)
    (hsol : ContextualSolvableSet h C d) :
    C.length ≤ cap h d := by
  exact contextualSolvableSet_length_le
    (responses := contextualResponseScores) (cap := cap)
    (fun _h₀ _g _s hcompat hne => contextualResponseScores_complete hcompat hne)
    hcap hconsistent hpd hsol

def maximumNatList : List Nat → Nat
  | [] => 0
  | n :: ns => max n (maximumNatList ns)

theorem le_maximumNatList_of_mem {xs : List Nat} {n : Nat} (h : n ∈ xs) :
    n ≤ maximumNatList xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst n
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maximumNatList_le_iff {xs : List Nat} {n : Nat} :
    maximumNatList xs ≤ n ↔ ∀ x ∈ xs, x ≤ n := by
  induction xs with
  | nil => simp [maximumNatList]
  | cons x xs ih =>
    simp only [maximumNatList, Nat.max_le]
    constructor
    · rintro ⟨hx, htail⟩ y hy
      cases hy with
      | head => simpa using hx
      | tail _ hmem => exact ih.mp htail y hmem
    · intro hall
      exact ⟨hall x (List.Mem.head _), ih.mpr (fun y hy => hall y (List.Mem.tail _ hy))⟩

theorem list_map_eq_of_forall_mem {α β : Type} {xs : List α}
    (f g : α → β) (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.Mem.head _)
    have htail : ∀ y ∈ xs, f y = g y := fun y hy => h y (List.Mem.tail _ hy)
    simp only [List.map_cons, hx, ih htail]

theorem sumMap_congr_of_forall_mem {β : Type} (f g : β → Nat) (xs : List β)
    (h : ∀ x ∈ xs, f x = g x) : sumMap f xs = sumMap g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.Mem.head _)
    have htail : ∀ y ∈ xs, f y = g y := fun y hy => h y (List.Mem.tail _ hy)
    simp only [sumMap, hx, ih htail]

theorem maximumNatList_map_applySym_eq {p c : Nat} (γ : GameSym p c)
    (f : Code p c → Nat) :
    maximumNatList ((allCodes p c).map (fun g => f (applySym γ g))) =
      maximumNatList ((allCodes p c).map f) := by
  apply Nat.le_antisymm
  · apply maximumNatList_le_iff.mpr
    intro n hn
    rcases List.mem_map.mp hn with ⟨g, hg, rfl⟩
    apply le_maximumNatList_of_mem
    exact List.mem_map.mpr ⟨applySym γ g, mem_allCodes _, rfl⟩
  · apply maximumNatList_le_iff.mpr
    intro n hn
    rcases List.mem_map.mp hn with ⟨g, hg, rfl⟩
    apply le_maximumNatList_of_mem
    refine List.mem_map.mpr ⟨applySym γ.symm g, mem_allCodes _, ?_⟩
    simp only [applySym_symm_right]

theorem sumMap_const_zero {β : Type} (xs : List β) :
    sumMap (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumMap, ih]

/--
The finite dynamic-programming capacity bound for a history. It maximizes over every legal
guess the conditional immediate win plus the bounds for each possible nonterminal response.
-/
def contextualCapacity {p c : Nat} (h : History p c) : Nat → Nat
  | 0 => 0
  | 1 => maximumNatList ((allCodes p c).map fun g =>
      if historyCompatibleB h g then 1 else 0)
  | d + 2 => maximumNatList ((allCodes p c).map fun g =>
      (if historyCompatibleB h g then 1 else 0) +
        sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
          (contextualResponseScores h g))

/-- The executable capacity recurrence is invariant under simultaneous history/code symmetry. -/
theorem contextualCapacity_mapHistorySym_applySym {p c : Nat} (γ : GameSym p c) :
    ∀ h d, contextualCapacity (mapHistorySym γ h) d = contextualCapacity h d := by
  intro h d
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero =>
      let fMap : Code p c → Nat := fun g =>
        if historyCompatibleB (mapHistorySym γ h) g then 1 else 0
      let fOrig : Code p c → Nat := fun g =>
        if historyCompatibleB h g then 1 else 0
      change maximumNatList ((allCodes p c).map fMap) =
        maximumNatList ((allCodes p c).map fOrig)
      have hlist : (allCodes p c).map fMap =
          (allCodes p c).map (fun g => fOrig (applySym γ.symm g)) := by
        apply list_map_eq_of_forall_mem
        intro g _
        have hbool : historyCompatibleB (mapHistorySym γ h) g =
            historyCompatibleB h (applySym γ.symm g) := by
          simpa only [applySym_symm_right] using
            (historyCompatibleB_mapHistorySym_applySym γ
              (h := h) (s := applySym γ.symm g))
        simp only [fMap, fOrig, hbool]
      calc
        maximumNatList ((allCodes p c).map fMap) =
            maximumNatList ((allCodes p c).map (fun g => fOrig (applySym γ.symm g))) :=
          congrArg maximumNatList hlist
        _ = maximumNatList ((allCodes p c).map fOrig) :=
          maximumNatList_map_applySym_eq γ.symm fOrig
    | succ d =>
      let fMap : Code p c → Nat := fun g =>
        (if historyCompatibleB (mapHistorySym γ h) g then 1 else 0) +
          sumMap (fun sc => contextualCapacity
            (mapHistorySym γ h ++ [(g, sc)]) (d + 1))
            (contextualResponseScores (mapHistorySym γ h) g)
      let fOrig : Code p c → Nat := fun g =>
        (if historyCompatibleB h g then 1 else 0) +
          sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
            (contextualResponseScores h g)
      change maximumNatList ((allCodes p c).map fMap) =
        maximumNatList ((allCodes p c).map fOrig)
      have hlist : (allCodes p c).map fMap =
          (allCodes p c).map (fun g => fOrig (applySym γ.symm g)) := by
        apply list_map_eq_of_forall_mem
        intro g _
        dsimp only [fMap, fOrig]
        have hbool : historyCompatibleB (mapHistorySym γ h) g =
            historyCompatibleB h (applySym γ.symm g) := by
          simpa only [applySym_symm_right] using
            (historyCompatibleB_mapHistorySym_applySym γ
              (h := h) (s := applySym γ.symm g))
        have hresponses : contextualResponseScores (mapHistorySym γ h) g =
            contextualResponseScores h (applySym γ.symm g) := by
          simpa only [applySym_symm_right] using
            (contextualResponseScores_mapHistorySym_applySym γ h (applySym γ.symm g))
        have hchild : ∀ sc ∈ contextualResponseScores h (applySym γ.symm g),
            contextualCapacity (mapHistorySym γ h ++ [(g, sc)]) (d + 1) =
              contextualCapacity (h ++ [(applySym γ.symm g, sc)]) (d + 1) := by
          intro sc _
          have hih := ih (h ++ [(applySym γ.symm g, sc)])
          have hhist : mapHistorySym γ (h ++ [(applySym γ.symm g, sc)]) =
              mapHistorySym γ h ++ [(g, sc)] := by
            simp [mapHistorySym, applySym_symm_right]
          rw [hhist] at hih
          exact hih
        have hsum :
            sumMap (fun sc => contextualCapacity (mapHistorySym γ h ++ [(g, sc)]) (d + 1))
                (contextualResponseScores (mapHistorySym γ h) g) =
              sumMap (fun sc => contextualCapacity (h ++ [(applySym γ.symm g, sc)]) (d + 1))
                (contextualResponseScores h (applySym γ.symm g)) := by
          rw [hresponses]
          exact sumMap_congr_of_forall_mem _ _ _ hchild
        simp only [hbool, hsum]
      calc
        maximumNatList ((allCodes p c).map fMap) =
            maximumNatList ((allCodes p c).map (fun g => fOrig (applySym γ.symm g))) :=
          congrArg maximumNatList hlist
        _ = maximumNatList ((allCodes p c).map fOrig) :=
          maximumNatList_map_applySym_eq γ.symm fOrig

/-- The value contributed by one particular guess in the capacity recurrence. -/
def contextualGuessCapacity {p c : Nat} (h : History p c) : Nat → Code p c → Nat
  | 0, _ => 0
  | 1, g => if historyCompatibleB h g then 1 else 0
  | d + 2, g =>
      (if historyCompatibleB h g then 1 else 0) +
        sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
          (contextualResponseScores h g)

/-- Rewrite a guess capacity at depth `d + 2` without reducing the concrete depth. -/
theorem contextualGuessCapacity_add_two_eq {p c : Nat} (h : History p c)
    (g : Code p c) (d : Nat) :
    contextualGuessCapacity h (d + 2) g =
      (if historyCompatibleB h g then 1 else 0) +
        sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
          (contextualResponseScores h g) := by
  rfl

/-- Bound one guess by explicit capacity bounds for every non-winning feedback bucket. -/
theorem contextualGuessCapacity_le_of_responseBounds {p c : Nat}
    (h : History p c) (g : Code p c) (d : Nat) (B : Score → Nat)
    (hchild : ∀ sc ∈ contextualResponseScores h g,
      contextualCapacity (h ++ [(g, sc)]) d ≤ B sc) :
    contextualGuessCapacity h (d + 1) g ≤
      (if historyCompatibleB h g then 1 else 0) +
        sumMap B (contextualResponseScores h g) := by
  cases d with
  | zero =>
    change (if historyCompatibleB h g then 1 else 0) ≤
      (if historyCompatibleB h g then 1 else 0) +
        sumMap B (contextualResponseScores h g)
    omega
  | succ d =>
    change (if historyCompatibleB h g then 1 else 0) +
        sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
          (contextualResponseScores h g) ≤
      (if historyCompatibleB h g then 1 else 0) +
        sumMap B (contextualResponseScores h g)
    exact Nat.add_le_add_left
      (sumMap_le_of_pointwise _ _ _ hchild) _

theorem sumMap_le_length_of_pointwise_le_one {β : Type} (f : β → Nat)
    (xs : List β) (h : ∀ x ∈ xs, f x ≤ 1) : sumMap f xs ≤ xs.length := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [sumMap, List.length_cons]
    have hx := h x (List.Mem.head _)
    have htail : sumMap f xs ≤ xs.length :=
      ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem contextualCapacity_one_le {p c : Nat} (h : History p c) :
    contextualCapacity h 1 ≤ 1 := by
  change maximumNatList ((allCodes p c).map fun g =>
    if historyCompatibleB h g then 1 else 0) ≤ 1
  apply maximumNatList_le_iff.mpr
  intro n hn
  rcases List.mem_map.mp hn with ⟨g, _, rfl⟩
  split <;> omega

theorem contextualGuessCapacity_two_le {p c : Nat} (h : History p c) (g : Code p c) :
    contextualGuessCapacity h 2 g ≤ 1 + (validNonWinScores p c).length := by
  change (if historyCompatibleB h g then 1 else 0) +
      sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) 1)
        (contextualResponseScores h g) ≤ 1 + (validNonWinScores p c).length
  have hwin : (if historyCompatibleB h g then 1 else 0) ≤ 1 := by
    split <;> omega
  have hsum : sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) 1)
      (contextualResponseScores h g) ≤ (contextualResponseScores h g).length :=
    sumMap_le_length_of_pointwise_le_one _ _
      (fun _ _ => contextualCapacity_one_le _)
  have hlen : (contextualResponseScores h g).length ≤ (validNonWinScores p c).length := by
    unfold contextualResponseScores
    rw [length_filterTrue]
    exact countMatching_le_length _ _
  omega

theorem contextualCapacity_two_le {p c : Nat} (h : History p c) :
    contextualCapacity h 2 ≤ 1 + (validNonWinScores p c).length := by
  change maximumNatList ((allCodes p c).map (contextualGuessCapacity h 2)) ≤
    1 + (validNonWinScores p c).length
  apply maximumNatList_le_iff.mpr
  intro n hn
  rcases List.mem_map.mp hn with ⟨g, _, rfl⟩
  exact contextualGuessCapacity_two_le h g

theorem ab510_validNonWinScores_length : (validNonWinScores 5 10).length = 19 := by
  decide

theorem ab510_contextualCapacity_two_le :
    contextualCapacity ([] : History 5 10) 2 ≤ 20 := by
  have h := contextualCapacity_two_le ([] : History 5 10)
  rw [ab510_validNonWinScores_length] at h
  omega

theorem contextualCapacity_eq_max_contextualGuessCapacity {p c : Nat}
    (h : History p c) (d : Nat) :
    contextualCapacity h (d + 1) =
      maximumNatList ((allCodes p c).map (contextualGuessCapacity h (d + 1))) := by
  cases d <;> rfl

/-- A single guess has the same recurrence value after simultaneously transforming history and guess. -/
theorem contextualGuessCapacity_mapHistorySym_applySym {p c : Nat} (γ : GameSym p c) :
    ∀ h d g,
      contextualGuessCapacity (mapHistorySym γ h) d (applySym γ g) =
        contextualGuessCapacity h d g := by
  intro h d g
  induction d generalizing h g with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero =>
      change (if historyCompatibleB (mapHistorySym γ h) (applySym γ g) then 1 else 0) =
        (if historyCompatibleB h g then 1 else 0)
      rw [historyCompatibleB_mapHistorySym_applySym]
    | succ d =>
      change (if historyCompatibleB (mapHistorySym γ h) (applySym γ g) then 1 else 0) +
          sumMap (fun sc => contextualCapacity
            (mapHistorySym γ h ++ [(applySym γ g, sc)]) (d + 1))
            (contextualResponseScores (mapHistorySym γ h) (applySym γ g)) =
        (if historyCompatibleB h g then 1 else 0) +
          sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
            (contextualResponseScores h g)
      have hresponses : contextualResponseScores (mapHistorySym γ h) (applySym γ g) =
          contextualResponseScores h g :=
        contextualResponseScores_mapHistorySym_applySym γ h g
      have hchild : ∀ sc ∈ contextualResponseScores h g,
          contextualCapacity (mapHistorySym γ h ++ [(applySym γ g, sc)]) (d + 1) =
            contextualCapacity (h ++ [(g, sc)]) (d + 1) := by
        intro sc _
        have hcap := contextualCapacity_mapHistorySym_applySym γ
          (h ++ [(g, sc)]) (d + 1)
        have hhist : mapHistorySym γ (h ++ [(g, sc)]) =
            mapHistorySym γ h ++ [(applySym γ g, sc)] := by
          simp [mapHistorySym]
        rw [hhist] at hcap
        exact hcap
      have hsum :
          sumMap (fun sc => contextualCapacity
            (mapHistorySym γ h ++ [(applySym γ g, sc)]) (d + 1))
              (contextualResponseScores (mapHistorySym γ h) (applySym γ g)) =
            sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
              (contextualResponseScores h g) := by
        rw [hresponses]
        exact sumMap_congr_of_forall_mem _ _ _ hchild
      rw [historyCompatibleB_mapHistorySym_applySym, hsum]

/--
If every legal guess is explicitly witnessed as a stabilizer-symmetry image of a listed
representative, a bound checked on those representatives bounds the full capacity maximum.
The coverage hypothesis is intentionally explicit; no external orbit generator is trusted.
-/
theorem contextualCapacity_le_of_stabilizerOrbitRepresentatives {p c : Nat}
    {h : History p c} {depth bound : Nat} (hdepth : 1 ≤ depth)
    (reps : List (Code p c))
    (hcover : ∀ g ∈ allCodes p c,
      ∃ r ∈ reps, ∃ γ : GameSym p c,
        mapHistorySym γ h = h ∧ applySym γ r = g)
    (hreps : ∀ r ∈ reps, contextualGuessCapacity h depth r ≤ bound) :
    contextualCapacity h depth ≤ bound := by
  cases depth with
  | zero => omega
  | succ d =>
    rw [contextualCapacity_eq_max_contextualGuessCapacity h d]
    apply maximumNatList_le_iff.mpr
    intro n hn
    rcases List.mem_map.mp hn with ⟨g, hg, rfl⟩
    rcases hcover g hg with ⟨r, hr, γ, hfixed, hmap⟩
    have hvalue : contextualGuessCapacity h (d + 1) g =
        contextualGuessCapacity h (d + 1) r := by
      calc
        contextualGuessCapacity h (d + 1) g =
            contextualGuessCapacity (mapHistorySym γ h) (d + 1) (applySym γ r) := by
              rw [hfixed, hmap]
        _ = contextualGuessCapacity h (d + 1) r :=
          contextualGuessCapacity_mapHistorySym_applySym γ h (d + 1) r
    exact hvalue ▸ hreps r hr

theorem contextualCapacity_recurrence {p c : Nat} (h : History p c)
    (d : Nat) (g : Code p c) :
    (if historyCompatibleB h g then 1 else 0) +
      sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) d)
        (contextualResponseScores h g) ≤ contextualCapacity h (d + 1) := by
  cases d with
  | zero =>
    have hsum : sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) 0)
        (contextualResponseScores h g) = 0 := by
      simpa only [contextualCapacity] using
        (sumMap_const_zero (contextualResponseScores h g))
    rw [hsum]
    change (if historyCompatibleB h g then 1 else 0) ≤
      maximumNatList ((allCodes p c).map fun g' =>
        if historyCompatibleB h g' then 1 else 0)
    apply le_maximumNatList_of_mem
    exact List.mem_map.mpr ⟨g, mem_allCodes g, rfl⟩
  | succ d =>
    change (if historyCompatibleB h g then 1 else 0) +
        sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (d + 1))
          (contextualResponseScores h g) ≤
      maximumNatList ((allCodes p c).map fun g' =>
        (if historyCompatibleB h g' then 1 else 0) +
          sumMap (fun sc => contextualCapacity (h ++ [(g', sc)]) (d + 1))
            (contextualResponseScores h g'))
    apply le_maximumNatList_of_mem
    exact List.mem_map.mpr ⟨g, mem_allCodes g, rfl⟩

/-- Every solvable candidate set is bounded by the executable contextual recurrence. -/
theorem contextualSolvableSet_length_le_contextualCapacity {p c : Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hconsistent : ∀ s ∈ C, compatibleWithHistory h s)
    (hpd : PairwiseDistinct C)
    (hsol : ContextualSolvableSet h C d) :
    C.length ≤ contextualCapacity h d := by
  exact contextualSolvableSet_length_le_of_contextualResponseScores
    (cap := contextualCapacity) (contextualCapacity_recurrence)
    hconsistent hpd hsol

/-- Remove a fixed history prefix from a longer history. -/
def stripHistoryPrefix {α : Type} : List α → List α → List α
  | [], xs => xs
  | _ :: _, [] => []
  | _ :: hs, _ :: xs => stripHistoryPrefix hs xs

theorem stripHistoryPrefix_append {α : Type} (pre rest : List α) :
    stripHistoryPrefix pre (pre ++ rest) = rest := by
  induction pre generalizing rest with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, stripHistoryPrefix]
    exact ih rest

/-- A solvability proof after a longer history also yields one after any fixed prefix.
The strategy for the prefix inserts the omitted suffix before the adaptive continuation. -/
theorem contextualSolvableSet_appendSuffix_to_prefix {p c : Nat}
    {pre suffix : History p c} {C : List (Code p c)} {d : Nat}
    (hsol : ContextualSolvableSet (pre ++ suffix) C d) :
    ContextualSolvableSet pre C d := by
  rcases hsol with ⟨σ, hσ⟩
  let τ : Strategy p c := fun hs =>
    σ ((pre ++ suffix) ++ stripHistoryPrefix pre hs)
  refine ⟨τ, ?_⟩
  intro s hs
  have hfunc : (fun rest => τ (pre ++ rest)) =
      (fun rest => σ ((pre ++ suffix) ++ rest)) := by
    funext rest
    simp [τ, stripHistoryPrefix_append]
  have hbase : solvesFrom σ s ((pre ++ suffix) ++ []) d := by
    simpa using hσ s hs
  have hleft : solvesFrom (fun rest => τ (pre ++ rest)) s [] d := by
    rw [hfunc]
    simpa using (solvesFrom_shift σ s (pre ++ suffix) [] d).mpr hbase
  simpa using (solvesFrom_shift τ s pre [] d).mp hleft

/-- A longer-history solvability proof is bounded by the capacity at its prefix. -/
theorem contextualSolvableSet_length_le_contextualCapacity_of_appendSuffix {p c : Nat}
    {pre suffix : History p c} {C : List (Code p c)} {d : Nat}
    (hconsistent : ∀ s ∈ C, compatibleWithHistory pre s)
    (hpd : PairwiseDistinct C)
    (hsol : ContextualSolvableSet (pre ++ suffix) C d) :
    C.length ≤ contextualCapacity pre d := by
  exact contextualSolvableSet_length_le_contextualCapacity hconsistent hpd
    (contextualSolvableSet_appendSuffix_to_prefix hsol)

/-- Any fresh-state strategy can be replayed after a fixed history by ignoring that prefix. -/
theorem solvableSet_to_contextualSolvableSet {p c : Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hsol : SolvableSet C d) : ContextualSolvableSet h C d := by
  rcases hsol with ⟨σ, hσ⟩
  let τ : Strategy p c := fun hs => σ (stripHistoryPrefix h hs)
  refine ⟨τ, ?_⟩
  intro s hs
  have hshift : (fun rest => τ (h ++ rest)) = σ := by
    funext rest
    simp [τ, stripHistoryPrefix_append]
  have hleft : solvesFrom (fun rest => τ (h ++ rest)) s [] d := by
    rw [hshift]
    exact hσ s hs
  simpa using (solvesFrom_shift τ s h [] d).mp hleft

/-- A strict contextual-capacity bound refutes fresh-state solvability of a consistent set. -/
theorem unsolvable_of_contextualCapacity_lt {p c : Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hconsistent : ∀ s ∈ C, compatibleWithHistory h s)
    (hpd : PairwiseDistinct C)
    (hgt : contextualCapacity h d < C.length) :
    ¬ SolvableSet C d := by
  intro hsol
  have hctx : ContextualSolvableSet h C d :=
    solvableSet_to_contextualSolvableSet hsol
  have hle := contextualSolvableSet_length_le_contextualCapacity
    hconsistent hpd hctx
  omega

theorem ab510_solvableSet_two_length_le {C : List (Code 5 10)}
    (hpd : PairwiseDistinct C) (hsol : ContextualSolvableSet [] C 2) :
    C.length ≤ 20 := by
  have hconsistent : ∀ s ∈ C, compatibleWithHistory ([] : History 5 10) s := by
    intro s hs
    simp [compatibleWithHistory]
  exact Nat.le_trans
    (contextualSolvableSet_length_le_contextualCapacity hconsistent hpd hsol)
    ab510_contextualCapacity_two_le

theorem ab510_no_strategy_solves_all_in_two :
    ¬ ∃ σ : Strategy 5 10,
      ∀ s ∈ allCodes 5 10, solvesFrom σ s [] 2 := by
  rintro ⟨σ, hσ⟩
  have hsol : ContextualSolvableSet [] (allCodes 5 10) 2 := ⟨σ, hσ⟩
  have hbound := ab510_solvableSet_two_length_le (distinct_allCodes 5 10) hsol
  have hcount : (allCodes 5 10).length = 30240 := by
    rw [length_allCodes]
    decide
  omega

theorem getElem?_mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons z zs ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      exact List.Mem.head _
    | succ k =>
      simp at h
      exact List.Mem.tail _ (ih h)

/-- Check that `reason` refutes guess `g` at `(C, m + 1)` using `verified` prior DAG nodes,
    and additionally checks that if `expectedSc = some sc`, the refuted bucket has score `sc`. -/
def checkGuessReason {p c : Nat} (verified : List (VerifiedLowerNode p c))
    (C : List (Code p c)) (m : Nat) (g : Code p c)
    (expectedSc : Option Score) (reason : RawGuessReason) : Bool :=
  match reason with
  | .capLeaf sc =>
    (match expectedSc with | none => true | some esc => decide (esc = sc)) &&
    decide (maxCap p c m < (filterBucket C g sc).length)
  | .collisionPair i₁ i₂ =>
    match C[i₁]?, C[i₂]? with
    | some s₁, some s₂ =>
      let sc := feedback g s₁
      (match expectedSc with | none => true | some esc => decide (esc = sc)) &&
      decide (1 ≤ m → m = 1) &&
      decide (m = 1) &&
      decide (s₁ ≠ s₂) &&
      decide (s₁ ≠ g) &&
      decide (s₂ ≠ g) &&
      decide (feedback g s₂ = sc)
    | _, _ => false
  | .childRef sc refIdx rawPi rawTau =>
    match verified[refIdx]?, parsePerm p rawPi, parsePerm c rawTau with
    | some refNode, some pi, some tau =>
      (match expectedSc with | none => true | some esc => decide (esc = sc)) &&
      decide (m ≤ refNode.depth) &&
      allBool (fun s => inList (applySym (pi, tau) s) (filterBucket C g sc)) refNode.cands
    | _, _, _ => false

theorem checkGuessReason_sound {p c : Nat}
    (verified : List (VerifiedLowerNode p c))
    (hver : ∀ v ∈ verified, ¬ SolvableSet v.cands v.depth)
    (C : List (Code p c)) (hpd : PairwiseDistinct C) (m : Nat) (g : Code p c)
    (expectedSc : Option Score) (reason : RawGuessReason)
    (hok : checkGuessReason verified C m g expectedSc reason = true) :
    ∃ sc : Score,
      (match expectedSc with | none => True | some esc => esc = sc) ∧
      ¬ SolvableSet (filterBucket C g sc) m := by
  cases reason with
  | capLeaf sc =>
    simp only [checkGuessReason, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨sc, ?_, unsolvable_of_gt_maxCap (distinct_filterTrue _ hpd) hok.2⟩
    cases expectedSc with
    | none => trivial
    | some esc => simpa using hok.1
  | collisionPair i₁ i₂ =>
    simp only [checkGuessReason] at hok
    cases hs₁ : C[i₁]? with
    | none => rw [hs₁] at hok; cases hok
    | some s₁ =>
      rw [hs₁] at hok
      cases hs₂ : C[i₂]? with
      | none => rw [hs₂] at hok; cases hok
      | some s₂ =>
        rw [hs₂] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hm1 : m = 1 := hok.1.1.1.1.2
        have hs12 : s₁ ≠ s₂ := hok.1.1.1.2
        have hs1g : s₁ ≠ g := hok.1.1.2
        have hs2g : s₂ ≠ g := hok.1.2
        have hfb2 : feedback g s₂ = feedback g s₁ := hok.2
        refine ⟨feedback g s₁, ?_, ?_⟩
        · cases expectedSc with
          | none => trivial
          | some esc => simpa using hok.1.1.1.1.1.1
        · rw [hm1]
          intro ⟨τ, hτ⟩
          have hm₁ : s₁ ∈ filterBucket C g (feedback g s₁) := by
            refine mem_filterTrue.mpr ⟨getElem?_mem hs₁, ?_⟩
            simp [hs1g]
          have hm₂ : s₂ ∈ filterBucket C g (feedback g s₁) := by
            refine mem_filterTrue.mpr ⟨getElem?_mem hs₂, ?_⟩
            simp [hs2g, hfb2]
          have h1 : τ [] = s₁ := (solvesWithin_one_iff τ s₁).mp (hτ s₁ hm₁)
          have h2 : τ [] = s₂ := (solvesWithin_one_iff τ s₂).mp (hτ s₂ hm₂)
          rw [h1] at h2
          exact hs12 h2
  | childRef sc refIdx rawPi rawTau =>
    simp only [checkGuessReason] at hok
    cases href : verified[refIdx]? with
    | none => rw [href] at hok; cases hok
    | some refNode =>
      rw [href] at hok
      cases hpi : parsePerm p rawPi with
      | none => rw [hpi] at hok; cases hok
      | some pi =>
        rw [hpi] at hok
        cases htau : parsePerm c rawTau with
        | none => rw [htau] at hok; cases hok
        | some tau =>
          rw [htau] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hunsol_ref := hver refNode (getElem?_mem href)
          have hsub : ∀ s ∈ refNode.cands, applySym (pi, tau) s ∈ filterBucket C g sc := by
            intro s hs
            exact inList_eq_true_iff.mp ((allBool_eq_true_iff.mp hok.2) s hs)
          refine ⟨sc, ?_, unsolvable_of_sym_subsumption (pi, tau) hunsol_ref hok.1.2 hsub⟩
          cases expectedSc with
          | none => trivial
          | some esc => simpa using hok.1.1

/-- Validated representative `(g_rep, sc_rep)` whose bucket is already verified unsolvable. -/
abbrev CheckedRep (p c : Nat) := Code p c × Score

def parseAndCheckReps {p c : Nat} (verified : List (VerifiedLowerNode p c))
    (C : List (Code p c)) (m : Nat) :
    List (List Nat × Score × RawGuessReason) → Option (List (CheckedRep p c))
  | [] => some []
  | (rawG, sc, reason) :: rest =>
    match parseCode p c rawG, parseAndCheckReps verified C m rest with
    | some g, some tail =>
      if checkGuessReason verified C m g (some sc) reason then
        some ((g, sc) :: tail)
      else none
    | _, _ => none

theorem parseAndCheckReps_sound {p c : Nat}
    (verified : List (VerifiedLowerNode p c))
    (hver : ∀ v ∈ verified, ¬ SolvableSet v.cands v.depth)
    (C : List (Code p c)) (hpd : PairwiseDistinct C) (m : Nat)
    (rawReps : List (List Nat × Score × RawGuessReason))
    (reps : List (CheckedRep p c))
    (hok : parseAndCheckReps verified C m rawReps = some reps) :
    ∀ pair ∈ reps, ¬ SolvableSet (filterBucket C pair.1 pair.2) m := by
  induction rawReps generalizing reps with
  | nil =>
    simp [parseAndCheckReps] at hok
    subst hok
    intro _ h; cases h
  | cons head tail ih =>
    match head with
    | (rawG, sc, reason) =>
    simp only [parseAndCheckReps] at hok
    cases hg : parseCode p c rawG with
    | none => rw [hg] at hok; cases hok
    | some g =>
      rw [hg] at hok
      cases htail : parseAndCheckReps verified C m tail with
      | none => simp [htail] at hok
      | some repTail =>
        simp [htail] at hok
        cases hchk : checkGuessReason verified C m g (some sc) reason with
        | false => simp [hchk] at hok
        | true =>
          simp [hchk] at hok
          subst hok
          intro pair hp
          cases hp with
          | head =>
            let ⟨sc', hsc_eq, hunsol⟩ :=
              checkGuessReason_sound verified hver C hpd m g (some sc) reason hchk
            dsimp at hsc_eq
            subst hsc_eq
            exact hunsol
          | tail _ hm =>
            exact ih repTail htail pair hm

/-- Find entry in `entries` matching `g` and check it.
    When `isFullUniv = true`, `C = allCodes p c`, so `applySym γ s ∈ C` holds by `mem_allCodes` in `O(1)`. -/
def checkSingleEntry {p c : Nat} (verified : List (VerifiedLowerNode p c))
    (reps : List (CheckedRep p c)) (C : List (Code p c)) (isFullUniv : Bool) (m : Nat)
    (entry : RawGuessEntry) : Option (Code p c) :=
  match entry with
  | .direct rawG reason =>
    match parseCode p c rawG with
    | none => none
    | some g =>
      if checkGuessReason verified C m g none reason then some g else none
  | .orbitSym rawG repIdx rawPi rawTau =>
    match parseCode p c rawG, reps[repIdx]?, parsePerm p rawPi, parsePerm c rawTau with
    | some g, some (gRep, scRep), some pi, some tau =>
      let γ : GameSym p c := (pi, tau)
      let stabOk :=
        if isFullUniv then true
        else allBool (fun s => inList (applySym γ s) C) (filterBucket C gRep scRep)
      if decide (applySym γ gRep = g) && stabOk then
        some g
      else none
    | _, _, _, _ => none

def collectRefutedGuesses {p c : Nat} (verified : List (VerifiedLowerNode p c))
    (reps : List (CheckedRep p c)) (C : List (Code p c)) (isFullUniv : Bool) (m : Nat) :
    List RawGuessEntry → Option (List (Code p c))
  | [] => some (reps.map Prod.fst)
  | e :: es =>
    match checkSingleEntry verified reps C isFullUniv m e,
          collectRefutedGuesses verified reps C isFullUniv m es with
    | some g, some rest => some (g :: rest)
    | _, _ => none

theorem collectRefutedGuesses_sound {p c : Nat}
    (verified : List (VerifiedLowerNode p c))
    (hver : ∀ v ∈ verified, ¬ SolvableSet v.cands v.depth)
    (reps : List (CheckedRep p c))
    (C : List (Code p c)) (m : Nat)
    (hreps : ∀ pair ∈ reps, ¬ SolvableSet (filterBucket C pair.1 pair.2) m) (hpd : PairwiseDistinct C)
    (isFullUniv : Bool) (hfull : isFullUniv = true → C = allCodes p c)
    (entries : List RawGuessEntry) (covered : List (Code p c))
    (hok : collectRefutedGuesses verified reps C isFullUniv m entries = some covered) :
    ∀ g ∈ covered, ∃ sc : Score, ¬ SolvableSet (filterBucket C g sc) m := by
  induction entries generalizing covered with
  | nil =>
    simp [collectRefutedGuesses] at hok
    subst hok
    intro g hg
    let ⟨pair, hpair, hfst⟩ := List.mem_map.mp hg
    subst hfst
    exact ⟨pair.2, hreps pair hpair⟩
  | cons e es ih =>
    simp only [collectRefutedGuesses] at hok
    cases he : checkSingleEntry verified reps C isFullUniv m e with
    | none => rw [he] at hok; cases hok
    | some g₀ =>
      rw [he] at hok
      cases hes : collectRefutedGuesses verified reps C isFullUniv m es with
      | none => simp [hes] at hok
      | some rest =>
        simp [hes] at hok
        subst hok
        intro g hg
        cases hg with
        | head =>
          cases e with
          | direct rawG reason =>
            simp only [checkSingleEntry] at he
            cases hpg : parseCode p c rawG with
            | none => simp [hpg] at he
            | some gParsed =>
              simp [hpg] at he
              cases hchk : checkGuessReason verified C m gParsed none reason with
              | false => simp [hchk] at he
              | true =>
                simp [hchk] at he
                subst he
                let ⟨sc, _, hunsol⟩ :=
                  checkGuessReason_sound verified hver C hpd m gParsed none reason hchk
                exact ⟨sc, hunsol⟩
          | orbitSym rawG repIdx rawPi rawTau =>
            simp only [checkSingleEntry] at he
            cases hpg : parseCode p c rawG with
            | none => simp [hpg] at he
            | some gParsed =>
              simp [hpg] at he
              cases hrep : reps[repIdx]? with
              | none => simp [hrep] at he
              | some repPair =>
                simp [hrep] at he
                cases hpi : parsePerm p rawPi with
                | none => simp [hpi] at he
                | some pi =>
                  simp [hpi] at he
                  cases htau : parsePerm c rawTau with
                  | none => simp [htau] at he
                  | some tau =>
                    simp [htau] at he
                    let stabOk :=
                      if isFullUniv then true
                      else allBool (fun s => inList (applySym (pi, tau) s) C)
                        (filterBucket C repPair.1 repPair.2)
                    cases hcond : (decide (applySym (pi, tau) repPair.1 = gParsed) && stabOk) with
                    | false =>
                      rcases he with ⟨⟨hmap, hstab⟩, _⟩
                      have hmap_true : decide (applySym (pi, tau) repPair.1 = gParsed) = true :=
                        decide_eq_true hmap
                      have hstab_true : stabOk = true := by
                        cases hfu : isFullUniv
                        · have hAll : allBool (fun s => inList (applySym (pi, tau) s) C)
                              (filterBucket C repPair.1 repPair.2) = true := by
                            simpa [hfu] using hstab
                          simpa [stabOk, hfu] using hAll
                        · simp [stabOk, hfu]
                      have hcond_true :
                          (decide (applySym (pi, tau) repPair.1 = gParsed) && stabOk) = true := by
                        simp [hmap_true, hstab_true]
                      rw [hcond_true] at hcond
                      cases hcond
                    | true =>
                      rcases he with ⟨_, hg_eq⟩
                      subst gParsed
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      have hunsol_rep := hreps repPair (getElem?_mem hrep)
                      have hstab : ∀ s ∈ filterBucket C repPair.1 repPair.2,
                          applySym (pi, tau) s ∈ C := by
                        intro s hs
                        cases hfu : isFullUniv
                        · have hso : allBool (fun s => inList (applySym (pi, tau) s) C)
                              (filterBucket C repPair.1 repPair.2) = true := by
                            dsimp only [stabOk] at hcond
                            simpa [hfu] using hcond.2
                          exact inList_eq_true_iff.mp ((allBool_eq_true_iff.mp hso) s hs)
                        · rw [hfull hfu]
                          exact mem_allCodes (applySym (pi, tau) s)
                      exact ⟨repPair.2,
                        bucket_unsolvable_of_guess_sym (pi, tau) hcond.1 hstab hunsol_rep⟩
        | tail _ hm =>
          exact ih rest hes g hm

/-- Check a single `RawLowerNode` given the prefix `verified` of earlier DAG nodes. -/
def checkLowerNode (p c : Nat) (verified : List (VerifiedLowerNode p c))
    (node : RawLowerNode) : Option (VerifiedLowerNode p c) :=
  match decodeNodeCandidates p c node with
  | none => none
  | some ⟨C, hpd⟩ =>
    let ok : Bool :=
      match node.rule with
      | .emptyDepth =>
        decide (node.depth = 0) && decide (1 ≤ C.length)
      | .capBound =>
        decide (maxCap p c node.depth < C.length)
      | .subsumed refIdx rawPi rawTau =>
        match verified[refIdx]?, parsePerm p rawPi, parsePerm c rawTau with
        | some refNode, some pi, some tau =>
          decide (node.depth ≤ refNode.depth) &&
          allBool (fun s => inList (applySym (pi, tau) s) C) refNode.cands
        | _, _, _ => false
      | .allGuessesCapBound =>
        match node.depth with
        | 0 => false
        | m + 1 =>
          allBool (fun g =>
            anyBool (fun sc => decide (maxCap p c m < (filterBucket C g sc).length))
              (validNonWinScores p c)
          ) (allCodes p c)
      | .branchGuesses rawReps entries =>
        match node.depth with
        | 0 => false
        | m + 1 =>
          match parseAndCheckReps verified C m rawReps with
          | none => false
          | some reps =>
            match collectRefutedGuesses verified reps C node.useAllCodes m entries with
            | none => false
            | some covered =>
              allBool (fun g => inList g covered) (allCodes p c)
    if ok then some ⟨node.depth, C, hpd⟩ else none

theorem checkLowerNode_sound {p c : Nat}
    (verified : List (VerifiedLowerNode p c))
    (hver : ∀ v ∈ verified, ¬ SolvableSet v.cands v.depth)
    (node : RawLowerNode) (vOut : VerifiedLowerNode p c)
    (hok : checkLowerNode p c verified node = some vOut) :
    ¬ SolvableSet vOut.cands vOut.depth := by
  simp only [checkLowerNode] at hok
  cases hdec : decodeNodeCandidates p c node with
  | none => rw [hdec] at hok; cases hok
  | some cPair =>
    rw [hdec] at hok
    match cPair with
    | ⟨C, hpd⟩ =>
    dsimp only at hok
    cases hrule : node.rule with
    | emptyDepth =>
      rw [hrule] at hok
      cases hcond : (decide (node.depth = 0) && decide (1 ≤ C.length)) with
      | false => simp [hcond] at hok
      | true =>
        simp [hcond] at hok
        subst hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rw [hcond.1]
        cases C with
        | nil => simp at hcond
        | cons s _ =>
          intro ⟨σ, hσ⟩
          exact hσ s (List.Mem.head _)
    | capBound =>
      rw [hrule] at hok
      cases hcond : decide (maxCap p c node.depth < C.length) with
      | false => simp [hcond] at hok
      | true =>
        simp [hcond] at hok
        subst hok
        simp only [decide_eq_true_eq] at hcond
        exact unsolvable_of_gt_maxCap hpd hcond
    | subsumed refIdx rawPi rawTau =>
      rw [hrule] at hok
      cases href : verified[refIdx]? with
      | none => simp [href] at hok
      | some refNode =>
        simp [href] at hok
        cases hpi : parsePerm p rawPi with
        | none => simp [hpi] at hok
        | some pi =>
          simp [hpi] at hok
          cases htau : parsePerm c rawTau with
          | none => simp [htau] at hok
          | some tau =>
            simp [htau] at hok
            cases hcond : (decide (node.depth ≤ refNode.depth) &&
                allBool (fun s => inList (applySym (pi, tau) s) C) refNode.cands) with
            | false =>
              rcases hok with ⟨⟨hdepth, hcover⟩, _⟩
              have hcond_true :
                  (decide (node.depth ≤ refNode.depth) &&
                    allBool (fun s => inList (applySym (pi, tau) s) C) refNode.cands) = true := by
                simp [decide_eq_true hdepth, hcover]
              rw [hcond_true] at hcond
              cases hcond
            | true =>
              rcases hok with ⟨_, hout⟩
              cases hout
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              have hunsol_ref := hver refNode (getElem?_mem href)
              have hsub : ∀ s ∈ refNode.cands, applySym (pi, tau) s ∈ C := by
                intro s hs
                exact inList_eq_true_iff.mp ((allBool_eq_true_iff.mp hcond.2) s hs)
              exact unsolvable_of_sym_subsumption (pi, tau) hunsol_ref hcond.1 hsub
    | allGuessesCapBound =>
      rw [hrule] at hok
      cases hd : node.depth with
      | zero => rw [hd] at hok; cases hok
      | succ m =>
        rw [hd] at hok
        cases hcond : allBool (fun g =>
            anyBool (fun sc => decide (maxCap p c m < (filterBucket C g sc).length))
              (validNonWinScores p c)) (allCodes p c) with
        | false => simp [hcond] at hok
        | true =>
          simp [hcond] at hok
          subst hok
          dsimp only
          intro ⟨σ, hσ⟩
          let g := σ []
          have hg_ok := (allBool_eq_true_iff.mp hcond) g (mem_allCodes g)
          let ⟨sc, _, hsc_gt⟩ := anyBool_eq_true_iff.mp hg_ok
          simp only [decide_eq_true_eq] at hsc_gt
          have hunsol_b := unsolvable_of_gt_maxCap (distinct_filterTrue _ hpd) hsc_gt
          exact refute_first_guess hunsol_b σ rfl hσ
    | branchGuesses rawReps entries =>
      rw [hrule] at hok
      cases hd : node.depth with
      | zero => rw [hd] at hok; cases hok
      | succ m =>
        rw [hd] at hok
        cases hreps : parseAndCheckReps verified C m rawReps with
        | none => simp [hreps] at hok
        | some reps =>
          simp [hreps] at hok
          cases hcov : collectRefutedGuesses verified reps C node.useAllCodes m entries with
          | none => simp [hcov] at hok
          | some covered =>
            simp [hcov] at hok
            cases hcond : allBool (fun g => inList g covered) (allCodes p c) with
            | false => simp [hcond] at hok
            | true =>
              simp [hcond] at hok
              subst hok
              dsimp only
              change ¬ SolvableSet C (m + 1)
              intro ⟨σ, hσ⟩
              let g := σ []
              have hg_in : g ∈ covered :=
                inList_eq_true_iff.mp ((allBool_eq_true_iff.mp hcond) g (mem_allCodes g))
              have hfull : node.useAllCodes = true → C = allCodes p c := by
                intro hu
                simp [decodeNodeCandidates, hu] at hdec
                exact hdec.symm
              have hreps_snd := parseAndCheckReps_sound verified hver C hpd m rawReps reps hreps
              have hcov_snd :=
                collectRefutedGuesses_sound verified hver reps C m hreps_snd hpd
                  node.useAllCodes hfull entries covered hcov
              let ⟨sc, hunsol_b⟩ := hcov_snd g hg_in
              exact refute_first_guess hunsol_b σ rfl hσ

/-- Process all DAG nodes sequentially in topological order. -/
def checkLowerNodes (p c : Nat) (acc : List (VerifiedLowerNode p c)) :
    List RawLowerNode → Option (List (VerifiedLowerNode p c))
  | [] => some acc
  | n :: ns =>
    match checkLowerNode p c acc n with
    | none => none
    | some v => checkLowerNodes p c (acc ++ [v]) ns

theorem checkLowerNodes_sound {p c : Nat}
    (acc : List (VerifiedLowerNode p c))
    (hacc : ∀ v ∈ acc, ¬ SolvableSet v.cands v.depth)
    (ns : List RawLowerNode) (out : List (VerifiedLowerNode p c))
    (hok : checkLowerNodes p c acc ns = some out) :
    ∀ v ∈ out, ¬ SolvableSet v.cands v.depth := by
  induction ns generalizing acc with
  | nil =>
    simp [checkLowerNodes] at hok
    subst hok
    exact hacc
  | cons n ns ih =>
    simp only [checkLowerNodes] at hok
    cases hv : checkLowerNode p c acc n with
    | none => rw [hv] at hok; cases hok
    | some v =>
      rw [hv] at hok
      have hv_snd := checkLowerNode_sound acc hacc n v hv
      apply ih (acc ++ [v]) _ hok
      intro u hu
      cases List.mem_append.mp hu with
      | inl h1 => exact hacc u h1
      | inr h2 =>
        cases h2 with
        | head => exact hv_snd
        | tail _ hm => cases hm

/-- Top-level boolean lower-bound certificate checker (`¬ Achievable p c d`). -/
def checkLower (p c d : Nat) (cert : RawLowerCert) : Bool :=
  match checkLowerNodes p c [] cert.nodes with
  | none => false
  | some verified =>
    match verified[cert.rootIdx]? with
    | none => false
    | some rootNode =>
      decide (d ≤ rootNode.depth)

/-- **Lower-Bound Certificate Soundness Theorem**:
    If `checkLower p c d cert = true`, then for EVERY adaptive strategy `σ : Strategy p c`,
    there exists a valid secret `s : Code p c` that `σ` FAILS to solve within `d` guesses. -/
theorem checkLower_sound {p c d : Nat} (cert : RawLowerCert)
    (hok : checkLower p c d cert = true) :
    ∀ strategy : Strategy p c, ∃ secret : Code p c, ¬ solvesWithin strategy secret d := by
  simp only [checkLower] at hok
  cases hall : checkLowerNodes p c [] cert.nodes with
  | none => rw [hall] at hok; cases hok
  | some verified =>
    rw [hall] at hok
    cases hroot : verified[cert.rootIdx]? with
    | none => simp [hroot] at hok
    | some rootNode =>
      simp [hroot] at hok
      have hunsol_all := checkLowerNodes_sound [] (fun _ h => nomatch h) cert.nodes verified hall
      have hunsol_root : ¬ SolvableSet rootNode.cands rootNode.depth :=
        hunsol_all rootNode (getElem?_mem hroot)
      intro σ
      apply Classical.byContradiction
      intro hno
      apply hunsol_root
      refine ⟨σ, ?_⟩
      intro s _
      have hs_d : solvesWithin σ s d :=
        Classical.byContradiction fun hns => hno ⟨s, hns⟩
      exact solvesWithin_mono hok hs_d

end ABVerify
