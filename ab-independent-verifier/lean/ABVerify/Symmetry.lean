/-
  ABVerify/Symmetry.lean
  ======================
  Machine-checked symmetry theory for `AB(p, c)`:
  1. Explicit bijections `FinPerm n` on `Fin n` with executable parser `parsePerm`.
  2. Symbol relabeling `relabelCode (τ : FinPerm c)` and feedback preservation.
  3. Position permutation `permutePos (π : FinPerm p)` and feedback preservation.
  4. Combined symmetry group `GameSym p c = S_p × S_c` and BOTH soundness theorems:
     - State canonicalization / subsumption (`unsolvable_of_sym_subsumption`)
     - Guess-orbit pruning under setwise `C`-stabilizer (`refuteGuess_of_sym`),
       making explicit the exact condition required for position/symbol symmetry at OR-nodes.
-/

import ABVerify.Enumeration

namespace ABVerify

/-! ### Explicit Bijections `FinPerm n` -/

structure FinPerm (n : Nat) where
  fwd : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv : ∀ i : Fin n, inv (fwd i) = i
  right_inv : ∀ i : Fin n, fwd (inv i) = i

def FinPerm.id (n : Nat) : FinPerm n where
  fwd := fun i => i
  inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def FinPerm.symm {n : Nat} (π : FinPerm n) : FinPerm n where
  fwd := π.inv
  inv := π.fwd
  left_inv := π.right_inv
  right_inv := π.left_inv

theorem FinPerm.fwd_inj {n : Nat} (π : FinPerm n) {a b : Fin n}
    (h : π.fwd a = π.fwd b) : a = b := by
  have h1 := congrArg π.inv h
  rw [π.left_inv, π.left_inv] at h1
  exact h1

theorem FinPerm.inv_inj {n : Nat} (π : FinPerm n) {a b : Fin n}
    (h : π.inv a = π.inv b) : a = b :=
  π.symm.fwd_inj h

/-- Helper: look up index of `target` in a `Nat` list. -/
def indexOfNat (target : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = target then 0 else 1 + indexOfNat target xs

/-- Helper: check `∀ x ∈ xs, pred x = true`. -/
def allBool {α : Type} (pred : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => pred x && allBool pred xs

theorem allBool_eq_true_iff {α : Type} {pred : α → Bool} {xs : List α} :
    allBool pred xs = true ↔ ∀ x ∈ xs, pred x = true := by
  induction xs with
  | nil => simp [allBool]
  | cons x xs ih =>
    simp only [allBool, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · intro ⟨hx, hxs⟩ y hy
      cases hy with
      | inl heq => subst heq; exact hx
      | inr hmem => exact hxs y hmem
    · intro hall
      exact ⟨hall x (Or.inl rfl), fun y hy => hall y (Or.inr hy)⟩

/-- Safely parse and verify an untrusted raw permutation `raw : List Nat` of `{0, ..., n-1}`.
    Zero trust in certificate input: constructs `fwd` and `inv` and verifies two-sided inverse
    on every `i ∈ finList n`. -/
def parsePerm (n : Nat) (raw : List Nat) : Option (FinPerm n) :=
  match n with
  | 0 =>
    if raw.isEmpty then some (FinPerm.id 0) else none
  | m + 1 =>
    let fwdFn : Fin (m + 1) → Fin (m + 1) := fun i =>
      let v := raw.getD i.val 0
      if h : v < m + 1 then ⟨v, h⟩ else ⟨0, Nat.zero_lt_succ m⟩
    let invFn : Fin (m + 1) → Fin (m + 1) := fun j =>
      let idx := indexOfNat j.val raw
      if h : idx < m + 1 then ⟨idx, h⟩ else ⟨0, Nat.zero_lt_succ m⟩
    let check : Fin (m + 1) → Bool := fun i =>
      decide (invFn (fwdFn i) = i) && decide (fwdFn (invFn i) = i)
    if hlen : raw.length = m + 1 then
      if hall : allBool check (finList (m + 1)) = true then
        some {
          fwd := fwdFn
          inv := invFn
          left_inv := fun i => by
            have hi := (allBool_eq_true_iff.mp hall) i (mem_finList i)
            simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hi
            exact hi.1
          right_inv := fun i => by
            have hi := (allBool_eq_true_iff.mp hall) i (mem_finList i)
            simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hi
            exact hi.2
        }
      else none
    else none

/-! ### 1. Symbol Relabeling (`τ ∈ S_c`) -/

def relabelCode {p c : Nat} (τ : FinPerm c) (x : Code p c) : Code p c where
  syms := x.syms.map τ.fwd
  length_eq := by simp [x.length_eq]
  distinct := pairwiseDistinct_map_inj (fun _ _ h => τ.fwd_inj h) x.distinct

theorem relabelCode_symm_left {p c : Nat} (τ : FinPerm c) (x : Code p c) :
    relabelCode τ.symm (relabelCode τ x) = x := by
  apply Code.ext
  simp only [relabelCode, FinPerm.symm, List.map_map]
  have hid : (τ.inv ∘ τ.fwd) = id := funext τ.left_inv
  rw [hid, List.map_id]

theorem relabelCode_symm_right {p c : Nat} (τ : FinPerm c) (x : Code p c) :
    relabelCode τ (relabelCode τ.symm x) = x :=
  relabelCode_symm_left τ.symm x

theorem exactMatches_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : ∀ a b, f a = f b → a = b) (xs ys : List α) :
    exactMatches (xs.map f) (ys.map f) = exactMatches xs ys := by
  induction xs generalizing ys with
  | nil => simp [exactMatches]
  | cons x xs ih =>
    cases ys with
    | nil => simp [exactMatches]
    | cons y ys =>
      simp only [List.map_cons, exactMatches, ih ys]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hfxy : f x ≠ f y := fun h => hxy (hinj x y h)
        simp [hxy, hfxy]

theorem inList_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : ∀ a b, f a = f b → a = b) (x : α) (ys : List α) :
    inList (f x) (ys.map f) = inList x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, inList]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hfxy : f x ≠ f y := fun h => hxy (hinj x y h)
      simp [hxy, hfxy, ih]

theorem countMatching_map {α β : Type} (pred : β → Bool) (f : α → β) (xs : List α) :
    countMatching pred (xs.map f) = countMatching (fun x => pred (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countMatching, ih]

/-- **Symbol Relabeling Soundness**: Symbol bijection preserves `feedback(g, s)` unconditionally. -/
theorem feedback_relabel {p c : Nat} (τ : FinPerm c) (g s : Code p c) :
    feedback (relabelCode τ g) (relabelCode τ s) = feedback g s := by
  simp only [feedback, relabelCode]
  have ha := exactMatches_map_inj τ.fwd (fun _ _ h => τ.fwd_inj h) g.syms s.syms
  have hc : commonCount (g.syms.map τ.fwd) (s.syms.map τ.fwd) = commonCount g.syms s.syms := by
    simp only [commonCount, countMatching_map]
    have hfun : (fun x => inList (τ.fwd x) (s.syms.map τ.fwd)) = (fun x => inList x s.syms) :=
      funext fun x => inList_map_inj τ.fwd (fun _ _ h => τ.fwd_inj h) x s.syms
    rw [hfun]
  rw [ha, hc]

/-! ### 2. Position Permutation (`π ∈ S_p`) -/

/-- Safe indexed symbol lookup on `Code p c`. -/
def codeGet {p c : Nat} (x : Code p c) (i : Fin p) : Symbol c :=
  x.syms[i.val]'(by rw [x.length_eq]; exact i.isLt)

theorem map_finList_getElem {α : Type} (xs : List α) :
    (finList xs.length).map (fun i : Fin xs.length => xs[i.val]'i.isLt) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, finList, List.map_cons, List.map_map]
    congr 1

theorem map_finList_codeGet {p c : Nat} (x : Code p c) :
    (finList p).map (codeGet x) = x.syms := by
  cases x with
  | mk syms hlen distinct =>
    cases hlen
    change (finList syms.length).map
      (fun i : Fin syms.length => syms[i.val]'i.isLt) = syms
    exact map_finList_getElem syms

theorem getElem_finList (n : Nat) (i : Nat) (hi : i < (finList n).length) :
    ((finList n)[i]'hi).val = i := by
  induction n generalizing i with
  | zero =>
    simp [finList] at hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [finList, List.length_cons, List.length_map] at hi
      have hk : k < (finList n).length := Nat.lt_of_succ_lt_succ hi
      simp only [finList, List.getElem_cons_succ, List.getElem_map, Fin.val_succ]
      rw [ih k hk]

theorem pairwiseDistinct_inj_on_mem {α β : Type} {f : α → β} {u : List α}
    (hpd : PairwiseDistinct (u.map f)) {a b : α} (ha : a ∈ u) (hb : b ∈ u)
    (hfab : f a = f b) : a = b := by
  induction u with
  | nil => cases ha
  | cons z zs ih =>
    simp only [List.map_cons] at hpd
    cases hpd with
    | cons hne hpd_zs =>
      cases ha with
      | head =>
        cases hb with
        | head => rfl
        | tail _ hb' =>
          exfalso
          exact hne (f b) (List.mem_map.mpr ⟨b, hb', rfl⟩) hfab
      | tail _ ha' =>
        cases hb with
        | head =>
          exfalso
          exact hne (f a) (List.mem_map.mpr ⟨a, ha', rfl⟩) hfab.symm
        | tail _ hb' =>
          exact ih hpd_zs ha' hb'

theorem codeGet_inj {p c : Nat} (x : Code p c) {i j : Fin p}
    (h : codeGet x i = codeGet x j) : i = j := by
  have hpd : PairwiseDistinct ((finList p).map (codeGet x)) := by
    rw [map_finList_codeGet]
    exact x.distinct
  exact pairwiseDistinct_inj_on_mem hpd (mem_finList i) (mem_finList j) h

/-- Permute positions of `x : Code p c` uniformly via `π : FinPerm p`:
    `(permutePos π x)[i] = x[π.fwd i]`. -/
def permutePos {p c : Nat} (π : FinPerm p) (x : Code p c) : Code p c where
  syms := (finList p).map (fun i => codeGet x (π.fwd i))
  length_eq := by simp [length_finList]
  distinct := by
    apply pairwiseDistinct_map_inj _ (distinct_finList p)
    intro i j hij
    exact π.fwd_inj (codeGet_inj x hij)

theorem codeGet_permutePos {p c : Nat} (π : FinPerm p) (x : Code p c) (i : Fin p) :
    codeGet (permutePos π x) i = codeGet x (π.fwd i) := by
  simp only [codeGet, permutePos, List.getElem_map]
  have hi : i.val < (finList p).length := by rw [length_finList]; exact i.isLt
  have hfin : (finList p)[i.val]'hi = i := Fin.ext (getElem_finList p i.val hi)
  rw [hfin]

theorem permutePos_symm_left {p c : Nat} (π : FinPerm p) (x : Code p c) :
    permutePos π.symm (permutePos π x) = x := by
  apply Code.ext
  have h : (permutePos π.symm (permutePos π x)).syms = (finList p).map (codeGet x) := by
    change (finList p).map (fun i => codeGet (permutePos π x) (π.inv i)) =
      (finList p).map (codeGet x)
    congr 1
    funext i
    rw [codeGet_permutePos, π.right_inv]
  rw [h, map_finList_codeGet]

theorem permutePos_symm_right {p c : Nat} (π : FinPerm p) (x : Code p c) :
    permutePos π (permutePos π.symm x) = x :=
  permutePos_symm_left π.symm x

/-! ### Bijection Sum Invariance over `finList n` -/

def filterTrue {α : Type} (pred : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if pred x then x :: filterTrue pred xs else filterTrue pred xs

theorem length_filterTrue {α : Type} (pred : α → Bool) (xs : List α) :
    (filterTrue pred xs).length = countMatching pred xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterTrue, countMatching]
    cases pred x <;> simp [ih] <;> omega

theorem mem_filterTrue {α : Type} {pred : α → Bool} {xs : List α} {x : α} :
    x ∈ filterTrue pred xs ↔ x ∈ xs ∧ pred x = true := by
  induction xs with
  | nil => simp [filterTrue]
  | cons z zs ih =>
    cases hpz : pred z
    · simp only [filterTrue, hpz, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro ⟨hm, hp⟩
        exact ⟨Or.inr hm, hp⟩
      · intro ⟨hm, hp⟩
        cases hm with
        | inl heq =>
          subst x
          simp [hpz] at hp
        | inr hm' => exact ⟨hm', hp⟩
    · simp only [filterTrue, hpz, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl heq => subst x; exact ⟨Or.inl rfl, hpz⟩
        | inr hm => exact ⟨Or.inr hm.1, hm.2⟩
      · intro ⟨hm, hp⟩
        cases hm with
        | inl heq => exact Or.inl heq
        | inr hm' => exact Or.inr ⟨hm', hp⟩

theorem distinct_filterTrue {α : Type} (pred : α → Bool) {xs : List α}
    (hxs : PairwiseDistinct xs) : PairwiseDistinct (filterTrue pred xs) := by
  induction hxs with
  | nil => exact .nil
  | @cons x xs hne _ ih =>
    simp only [filterTrue]
    cases pred x
    · exact ih
    · refine .cons ?_ ih
      intro y hy
      exact hne y (mem_filterTrue.mp hy).1

theorem countMatching_comp_perm {n : Nat} (π : FinPerm n) (pred : Fin n → Bool) :
    countMatching (fun i => pred (π.fwd i)) (finList n) =
      countMatching pred (finList n) := by
  let S := filterTrue pred (finList n)
  have hS_pd : PairwiseDistinct S := distinct_filterTrue pred (distinct_finList n)
  have hS_inv_pd : PairwiseDistinct (S.map π.inv) :=
    pairwiseDistinct_map_inj (fun _ _ h => π.inv_inj h) hS_pd
  have hpred_iff : ∀ i : Fin n, pred (π.fwd i) = inList i (S.map π.inv) := by
    intro i
    cases hp : pred (π.fwd i)
    · apply (inList_eq_false_iff.mpr ?_).symm
      intro hmem
      let ⟨y, hyS, hyinv⟩ := List.mem_map.mp hmem
      have hfw : π.fwd i = y := by
        rw [← hyinv, π.right_inv]
      have hpy : pred y = true := (mem_filterTrue.mp hyS).2
      rw [hfw] at hp
      rw [hp] at hpy
      cases hpy
    · apply (inList_eq_true_iff.mpr ?_).symm
      refine List.mem_map.mpr ⟨π.fwd i, ?_, π.left_inv i⟩
      exact mem_filterTrue.mpr ⟨mem_finList (π.fwd i), hp⟩
  have hfun : (fun i => pred (π.fwd i)) = (fun i => inList i (S.map π.inv)) :=
    funext hpred_iff
  rw [hfun]
  rw [countMatching_inList_eq_length (distinct_finList n) hS_inv_pd (fun y _ => mem_finList y)]
  simpa [S] using length_filterTrue pred (finList n)

theorem exactMatches_map_pair {α β : Type} [DecidableEq β]
    (fg fs : α → β) (u : List α) :
    exactMatches (u.map fg) (u.map fs) =
      countMatching (fun a => if fg a = fs a then true else false) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp [exactMatches, countMatching, ih]

theorem inList_permutePos {p c : Nat} (π : FinPerm p) (s : Code p c) (y : Symbol c) :
    inList y (permutePos π s).syms = inList y s.syms := by
  cases h : inList y s.syms
  · apply inList_eq_false_iff.mpr
    intro hmem
    simp only [permutePos] at hmem
    let ⟨i, _, hy⟩ := List.mem_map.mp hmem
    have hmem_s : y ∈ s.syms := by
      rw [← map_finList_codeGet s]
      exact List.mem_map.mpr ⟨π.fwd i, mem_finList (π.fwd i), hy⟩
    exact (inList_eq_false_iff.mp h) hmem_s
  · apply inList_eq_true_iff.mpr
    have hmem_s : y ∈ (finList p).map (codeGet s) := by
      rw [map_finList_codeGet s]
      exact inList_eq_true_iff.mp h
    let ⟨k, _, hy⟩ := List.mem_map.mp hmem_s
    simp only [permutePos]
    refine List.mem_map.mpr ⟨π.inv k, mem_finList (π.inv k), ?_⟩
    rw [π.right_inv]
    exact hy

/-- **Position Permutation Feedback Theorem**:
    Applying the SAME bijection `π : FinPerm p` to BOTH `g` and `s` preserves `feedback(g, s)`. -/
theorem feedback_permutePos {p c : Nat} (π : FinPerm p) (g s : Code p c) :
    feedback (permutePos π g) (permutePos π s) = feedback g s := by
  have ha : exactMatches (permutePos π g).syms (permutePos π s).syms =
      exactMatches g.syms s.syms := by
    have hg := map_finList_codeGet g
    have hs := map_finList_codeGet s
    simp only [permutePos]
    rw [exactMatches_map_pair]
    rw [countMatching_comp_perm π (fun k => if codeGet g k = codeGet s k then true else false)]
    rw [← exactMatches_map_pair, hg, hs]
  have hc : commonCount (permutePos π g).syms (permutePos π s).syms =
      commonCount g.syms s.syms := by
    have hg := map_finList_codeGet g
    have hfun1 : (fun x => inList x (permutePos π s).syms) = (fun x => inList x s.syms) :=
      funext (inList_permutePos π s)
    simp only [commonCount]
    rw [hfun1]
    simp only [permutePos, countMatching_map]
    rw [countMatching_comp_perm π (fun k => inList (codeGet g k) s.syms)]
    rw [← countMatching_map (fun x => inList x s.syms) (codeGet g) (finList p), hg]
  simp only [feedback, ha, hc]

/-! ### 3. Combined Symmetry Group `GameSym p c = S_p × S_c` and Soundness Theorems -/

abbrev GameSym (p c : Nat) := FinPerm p × FinPerm c

def GameSym.id (p c : Nat) : GameSym p c := (FinPerm.id p, FinPerm.id c)

def applySym {p c : Nat} (γ : GameSym p c) (x : Code p c) : Code p c :=
  relabelCode γ.2 (permutePos γ.1 x)

theorem relabelCode_permutePos_comm {p c : Nat} (π : FinPerm p) (τ : FinPerm c) (x : Code p c) :
    relabelCode τ (permutePos π x) = permutePos π (relabelCode τ x) := by
  apply Code.ext
  simp only [relabelCode, permutePos, List.map_map]
  congr 1
  funext i
  simp [Function.comp, codeGet]

def GameSym.symm {p c : Nat} (γ : GameSym p c) : GameSym p c :=
  (γ.1.symm, γ.2.symm)

theorem applySym_symm_left {p c : Nat} (γ : GameSym p c) (x : Code p c) :
    applySym γ.symm (applySym γ x) = x := by
  simp only [applySym, GameSym.symm]
  rw [← relabelCode_permutePos_comm, relabelCode_symm_left, permutePos_symm_left]

theorem applySym_symm_right {p c : Nat} (γ : GameSym p c) (x : Code p c) :
    applySym γ (applySym γ.symm x) = x :=
  applySym_symm_left γ.symm x

theorem applySym_inj {p c : Nat} (γ : GameSym p c) {a b : Code p c}
    (h : applySym γ a = applySym γ b) : a = b := by
  have h1 := congrArg (applySym γ.symm) h
  rw [applySym_symm_left, applySym_symm_left] at h1
  exact h1

theorem feedback_applySym {p c : Nat} (γ : GameSym p c) (g s : Code p c) :
    feedback (applySym γ g) (applySym γ s) = feedback g s := by
  simp only [applySym]
  rw [feedback_relabel, feedback_permutePos]

/-! ### Candidate-Set Solvability and Impossibility Soundness -/

/-- A candidate set `C` is solvable within `d` guesses if some adaptive strategy solves all `s ∈ C`. -/
def SolvableSet {p c : Nat} (C : List (Code p c)) (d : Nat) : Prop :=
  ∃ σ : Strategy p c, ∀ s ∈ C, solvesWithin σ s d

theorem solvableSet_mono {p c : Nat} {C₀ C : List (Code p c)} {d' d : Nat}
    (hsub : ∀ s ∈ C₀, s ∈ C) (hd : d' ≤ d) (hsol : SolvableSet C d') :
    SolvableSet C₀ d :=
  let ⟨σ, hσ⟩ := hsol
  ⟨σ, fun s hs => solvesWithin_mono hd (hσ s (hsub s hs))⟩

def mapHistorySym {p c : Nat} (γ : GameSym p c) (h : History p c) : History p c :=
  h.map (fun entry => (applySym γ entry.1, entry.2))

/-- Conjugate strategy under symmetry `γ`. -/
def conjStrategy {p c : Nat} (γ : GameSym p c) (τ_strat : Strategy p c) : Strategy p c :=
  fun h => applySym γ.symm (τ_strat (mapHistorySym γ h))

theorem solvesFrom_conjStrategy {p c : Nat} (γ : GameSym p c) (τ_strat : Strategy p c)
    (s : Code p c) (h : History p c) (d : Nat)
    (hsol : solvesFrom τ_strat (applySym γ s) (mapHistorySym γ h) d) :
    solvesFrom (conjStrategy γ τ_strat) s h d := by
  induction d generalizing h with
  | zero => exact hsol
  | succ d ih =>
    simp only [solvesFrom] at hsol ⊢
    let g' := τ_strat (mapHistorySym γ h)
    cases hsol with
    | inl heq =>
      left
      simp only [conjStrategy]
      have h1 : applySym γ.symm g' = applySym γ.symm (applySym γ s) := congrArg (applySym γ.symm) heq
      rwa [applySym_symm_left] at h1
    | inr hrest =>
      right
      apply ih
      have hg_eq : applySym γ (conjStrategy γ τ_strat h) = g' := by
        simp [g', conjStrategy, applySym_symm_right]
      have hfb_eq : feedback (conjStrategy γ τ_strat h) s = feedback g' (applySym γ s) := by
        rw [← feedback_applySym γ (conjStrategy γ τ_strat h) s, hg_eq]
      simp only [mapHistorySym, List.map_append, List.map_cons, List.map_nil]
      rw [hg_eq, hfb_eq]
      exact hrest

/-- **State-Symmetry Soundness Theorem**:
    If `C_ref` is unsolvable in `d_ref` guesses, `d ≤ d_ref`, and `γ(C_ref) ⊆ C`
    for ANY `(π, τ) ∈ S_p × S_c`, then `C` is unsolvable in `d` guesses. -/
theorem unsolvable_of_sym_subsumption {p c : Nat} (γ : GameSym p c)
    {C_ref C : List (Code p c)} {d d_ref : Nat}
    (hunsol : ¬ SolvableSet C_ref d_ref)
    (hd : d ≤ d_ref)
    (hsub : ∀ s ∈ C_ref, applySym γ s ∈ C) :
    ¬ SolvableSet C d := by
  intro ⟨τ_strat, hτ⟩
  apply hunsol
  refine ⟨conjStrategy γ τ_strat, ?_⟩
  intro s hs
  have hs' : solvesWithin τ_strat (applySym γ s) d := hτ (applySym γ s) (hsub s hs)
  have hs_ref : solvesWithin τ_strat (applySym γ s) d_ref := solvesWithin_mono hd hs'
  exact solvesFrom_conjStrategy γ τ_strat s [] d_ref hs_ref

/-- Filter candidates in `C` remaining after guessing `g` and receiving feedback `sc` (and `s ≠ g`). -/
def filterBucket {p c : Nat} (C : List (Code p c)) (g : Code p c) (sc : Score) :
    List (Code p c) :=
  filterTrue (fun s => decide (s ≠ g) && decide (feedback g s = sc)) C

/-- **Single-Guess Refutation Step**:
    If `filterBucket C g sc` is unsolvable in `m` steps, then NO strategy starting with
    first guess `σ [] = g` can solve all `s ∈ C` within `m + 1` steps. -/
theorem refute_first_guess {p c : Nat} {C : List (Code p c)} {g : Code p c}
    {sc : Score} {m : Nat}
    (hbucket : ¬ SolvableSet (filterBucket C g sc) m)
    (σ : Strategy p c) (hg : σ [] = g) :
    ¬ (∀ s ∈ C, solvesWithin σ s (m + 1)) := by
  intro hall
  apply hbucket
  refine ⟨fun rest => σ ([(g, sc)] ++ rest), ?_⟩
  intro s hs
  have hmem := mem_filterTrue.mp hs
  have hsC : s ∈ C := hmem.1
  have hcond := hmem.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hs_ne : s ≠ g := hcond.1
  have hfb : feedback g s = sc := hcond.2
  have hstep := hall s hsC
  simp only [solvesWithin, solvesFrom, hg, List.nil_append] at hstep
  cases hstep with
  | inl heq => exact absurd heq.symm hs_ne
  | inr hrest =>
    rw [hfb] at hrest
    exact (solvesFrom_shift σ s [(g, sc)] [] m).mpr hrest

/-- **Guess-Orbit Stabilizer Soundness Theorem**:
    Reveals the EXACT condition under which symmetry `γ = (π, τ)` may prune guess `g₂`
    at an OR-node `(C, m + 1)` from an already-refuted representative guess `g₁`:
    `g₂ = applySym γ g₁` AND `γ` maps `filterBucket C g₁ sc` into `C`
    (in particular satisfied whenever `γ` stabilizes `C`: `∀ s ∈ C, applySym γ s ∈ C`). -/
theorem bucket_unsolvable_of_guess_sym {p c : Nat} (γ : GameSym p c)
    {C : List (Code p c)} {g₁ g₂ : Code p c} {sc : Score} {m : Nat}
    (hg : applySym γ g₁ = g₂)
    (hstab : ∀ s ∈ filterBucket C g₁ sc, applySym γ s ∈ C)
    (hunsol₁ : ¬ SolvableSet (filterBucket C g₁ sc) m) :
    ¬ SolvableSet (filterBucket C g₂ sc) m := by
  apply unsolvable_of_sym_subsumption γ hunsol₁ (Nat.le_refl m)
  intro s hs
  have hmem := mem_filterTrue.mp hs
  have hcond := hmem.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  refine mem_filterTrue.mpr ⟨hstab s hs, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · intro heq
    rw [← hg] at heq
    exact hcond.1 (applySym_inj γ heq)
  · rw [← hg, feedback_applySym]
    exact hcond.2

end ABVerify
