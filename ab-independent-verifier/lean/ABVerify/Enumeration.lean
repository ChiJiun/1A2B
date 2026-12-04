/-
  ABVerify/Enumeration.lean
  =========================
  Exhaustive duplicate-free code enumeration `allCodes p c` with machine-checked:
  1. Completeness: `∀ s : Code p c, s ∈ allCodes p c`
  2. Distinctness: `PairwiseDistinct (allCodes p c)`
  3. Exact secret count: `(allCodes p c).length = permCount c p` with
     `permCount c p * factorial (c - p) = factorial c` (`P(c, p) = c! / (c - p)!`).
-/

import ABVerify.Spec

namespace ABVerify

/-! ### Elementary List Helpers (Version-Independent Pure `Init`) -/

def flatMapList {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ flatMapList f xs

theorem mem_flatMapList {α β : Type} {f : α → List β} {xs : List α} {b : β} :
    b ∈ flatMapList f xs ↔ ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil =>
    simp [flatMapList]
  | cons x xs ih =>
    simp only [flatMapList, List.mem_append, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hfx => exact ⟨x, Or.inl rfl, hfx⟩
      | inr hrest =>
        let ⟨a, ha, hfa⟩ := hrest
        exact ⟨a, Or.inr ha, hfa⟩
    · intro ⟨a, ha, hfa⟩
      cases ha with
      | inl heq =>
        subst heq
        exact Or.inl hfa
      | inr hmem =>
        exact Or.inr ⟨a, hmem, hfa⟩

theorem length_flatMapList_const {α β : Type} (f : α → List β) (xs : List α) (k : Nat)
    (hk : ∀ a ∈ xs, (f a).length = k) :
    (flatMapList f xs).length = k * xs.length := by
  induction xs with
  | nil =>
    simp [flatMapList]
  | cons x xs ih =>
    simp only [flatMapList, List.length_append, List.length_cons]
    have hx : (f x).length = k := hk x (List.Mem.head _)
    have hxs : ∀ a ∈ xs, (f a).length = k := fun a ha => hk a (List.Mem.tail _ ha)
    rw [hx, ih hxs, Nat.mul_succ]
    omega

theorem pairwiseDistinct_append {α : Type} {xs ys : List α}
    (hxs : PairwiseDistinct xs) (hys : PairwiseDistinct ys)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    PairwiseDistinct (xs ++ ys) := by
  induction hxs with
  | nil => simpa using hys
  | @cons x xs' hne _ ih =>
    simp only [List.cons_append]
    refine .cons ?_ (ih (fun a ha b hb => hdisj a (List.Mem.tail _ ha) b hb))
    intro z hz
    cases List.mem_append.mp hz with
    | inl hzx => exact hne z hzx
    | inr hzy => exact hdisj x (List.Mem.head _) z hzy

theorem pairwiseDistinct_flatMapList {α β : Type} (f : α → List β) (xs : List α)
    (hxs : PairwiseDistinct xs)
    (hf : ∀ a ∈ xs, PairwiseDistinct (f a))
    (hdisj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, a₁ ≠ a₂ → ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, b₁ ≠ b₂) :
    PairwiseDistinct (flatMapList f xs) := by
  induction hxs with
  | nil => exact .nil
  | @cons x xs' hne _ ih =>
    simp only [flatMapList]
    apply pairwiseDistinct_append
    · exact hf x (List.Mem.head _)
    · exact ih (fun a ha => hf a (List.Mem.tail _ ha))
        (fun a₁ ha₁ a₂ ha₂ h12 => hdisj a₁ (List.Mem.tail _ ha₁) a₂ (List.Mem.tail _ ha₂) h12)
    · intro b₁ hb₁ b₂ hb₂
      let ⟨a₂, ha₂, hfa₂⟩ := mem_flatMapList.mp hb₂
      exact hdisj x (List.Mem.head _) a₂ (List.Mem.tail _ ha₂) (hne a₂ ha₂) b₁ hb₁ b₂ hfa₂

/-! ### Complete Enumeration of `Fin n` -/

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [finList, ih]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    match x with
    | ⟨0, _⟩ =>
      simp [finList]
    | ⟨k + 1, hlt⟩ =>
      simp only [finList, List.mem_cons]
      right
      have hk : k < n := Nat.lt_of_succ_lt_succ hlt
      have hmem : (⟨k, hk⟩ : Fin n) ∈ finList n := ih ⟨k, hk⟩
      exact List.mem_map.mpr ⟨⟨k, hk⟩, hmem, rfl⟩

theorem pairwiseDistinct_map_inj {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hxs : PairwiseDistinct xs) :
    PairwiseDistinct (xs.map f) := by
  induction hxs with
  | nil => exact .nil
  | @cons x xs' hne _ ih =>
    simp only [List.map_cons]
    refine .cons ?_ ih
    intro y hy hxy
    let ⟨a, ha, hfa⟩ := List.mem_map.mp hy
    subst hfa
    exact hne a ha (hinj x a hxy)

theorem distinct_finList (n : Nat) : PairwiseDistinct (finList n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    simp only [finList]
    refine .cons ?_ ?_
    · intro y hy h0
      let ⟨a, _, hfa⟩ := List.mem_map.mp hy
      subst hfa
      have hval : (0 : Nat) = a.val + 1 := congrArg Fin.val h0
      omega
    · apply pairwiseDistinct_map_inj _ ih
      intro a b hab
      have hval : a.val + 1 = b.val + 1 := congrArg Fin.val hab
      exact Fin.ext (by omega)

/-! ### Counting Distinct Subsets Inside `finList c` -/

theorem countMatching_false {α : Type} (xs : List α) :
    countMatching (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [countMatching, ih]

theorem countMatching_eq_zero_of_forall_false {α : Type} (pred : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, pred x = false) :
    countMatching pred xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : pred x = false := h x (List.Mem.head _)
    have hxs : ∀ z ∈ xs, pred z = false := fun z hz => h z (List.Mem.tail _ hz)
    simp [countMatching, hx, ih hxs]

theorem countMatching_single {α : Type} [DecidableEq α] {u : List α} {y : α}
    (hu : PairwiseDistinct u) (hy : y ∈ u) :
    countMatching (fun x => if x = y then true else false) u = 1 := by
  induction hu with
  | nil => cases hy
  | @cons z zs hne _ ih =>
    simp only [countMatching]
    by_cases hzy : z = y
    · subst hzy
      have hzero : countMatching (fun x => decide (x = z)) zs = 0 := by
        apply countMatching_eq_zero_of_forall_false
        intro w hw
        have hzw : w ≠ z := fun hwz => hne w hw hwz.symm
        simp [hzw]
      simp [hzero]
    · cases hy with
      | head => exact absurd rfl hzy
      | tail _ hy' =>
        simpa [hzy] using ih hy'

theorem countMatching_disjoint_or {α : Type} (p q : α → Bool) (u : List α)
    (hdisj : ∀ x ∈ u, ¬ (p x = true ∧ q x = true)) :
    countMatching (fun x => p x || q x) u =
      countMatching p u + countMatching q u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx := hdisj x (List.Mem.head _)
    have hxs : ∀ z ∈ xs, ¬ (p z = true ∧ q z = true) :=
      fun z hz => hdisj z (List.Mem.tail _ hz)
    simp only [countMatching, ih hxs]
    by_cases hp : p x = true
    · by_cases hq : q x = true
      · exact False.elim (hx ⟨hp, hq⟩)
      · simp [hp, hq] <;> omega
    · by_cases hq : q x = true
      · simp [hp, hq] <;> omega
      · simp [hp, hq] <;> omega

theorem countMatching_inList_eq_length {α : Type} [DecidableEq α]
    {u ys : List α} (hu : PairwiseDistinct u) (hys : PairwiseDistinct ys)
    (hsub : ∀ y ∈ ys, y ∈ u) :
    countMatching (fun x => inList x ys) u = ys.length := by
  induction hys with
  | nil =>
    simp [inList, countMatching_false]
  | @cons y ys' hne _ ih =>
    have hy_u : y ∈ u := hsub y (List.Mem.head _)
    have hys_u : ∀ z ∈ ys', z ∈ u := fun z hz => hsub z (List.Mem.tail _ hz)
    have hfun : (fun x => inList x (y :: ys')) =
        (fun x => (if x = y then true else false) || inList x ys') := by
      funext x
      simp only [inList]
      by_cases hxy : x = y <;> simp [hxy]
    rw [hfun]
    rw [countMatching_disjoint_or _ _ u]
    · rw [countMatching_single hu hy_u, ih hys_u]
      simp only [List.length_cons]
      omega
    · intro x _ ⟨hxy, hin⟩
      have hx_eq : x = y := by
        split at hxy
        · assumption
        · contradiction
      subst hx_eq
      exact hne x (inList_eq_true_iff.mp hin) rfl

/-! ### Exhaustive Code Enumeration `allCodes p c` -/

/-- Prepend every symbol from `cand` that does not already appear in `tail`. -/
def extendCode {p c : Nat} (tail : Code p c) : List (Symbol c) → List (Code (p + 1) c)
  | [] => []
  | x :: xs =>
    if h : inList x tail.syms = false then
      have hne : ∀ y ∈ tail.syms, x ≠ y := by
        intro y hy hxy
        subst hxy
        exact (inList_eq_false_iff.mp h) hy
      ⟨x :: tail.syms, by simp [tail.length_eq], .cons hne tail.distinct⟩ :: extendCode tail xs
    else
      extendCode tail xs

/-- Exhaustive enumeration of all duplicate-free length-`p` codes over `Fin c`. -/
def allCodes : (p c : Nat) → List (Code p c)
  | 0, _ => [⟨[], rfl, .nil⟩]
  | p + 1, c => flatMapList (fun tail => extendCode tail (finList c)) (allCodes p c)

theorem mem_extendCode {p c : Nat} (tail : Code p c) (cand : List (Symbol c))
    (g : Code (p + 1) c) :
    g ∈ extendCode tail cand ↔
      ∃ x ∈ cand, inList x tail.syms = false ∧ g.syms = x :: tail.syms := by
  induction cand with
  | nil =>
    simp [extendCode]
  | cons z zs ih =>
    simp only [extendCode]
    split
    · next hz =>
      simp only [List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq =>
          exact ⟨z, Or.inl rfl, hz, congrArg Code.syms heq⟩
        | inr hrest =>
          let ⟨x, hx, hnot, hsyms⟩ := hrest
          exact ⟨x, Or.inr hx, hnot, hsyms⟩
      · intro ⟨x, hx, hnot, hsyms⟩
        cases hx with
        | inl heq =>
          subst x
          left
          exact Code.ext hsyms
        | inr hx' =>
          right
          exact ⟨x, hx', hnot, hsyms⟩
    · next hz =>
      rw [ih]
      constructor
      · intro ⟨x, hx, hnot, hsyms⟩
        exact ⟨x, List.Mem.tail _ hx, hnot, hsyms⟩
      · intro ⟨x, hx, hnot, hsyms⟩
        cases hx with
        | head =>
          exfalso
          exact hz hnot
        | tail _ hx' =>
          exact ⟨x, hx', hnot, hsyms⟩

/-- **Completeness of `allCodes`**: Every valid `Code p c` appears in `allCodes p c`. -/
theorem mem_allCodes {p c : Nat} (s : Code p c) : s ∈ allCodes p c := by
  induction p with
  | zero =>
    cases hs : s.syms with
    | nil =>
      simp only [allCodes, List.mem_singleton]
      exact Code.ext hs
    | cons _ _ =>
      have hlen := s.length_eq
      rw [hs] at hlen
      simp at hlen
  | succ p ih =>
    cases hs : s.syms with
    | nil =>
      have hlen := s.length_eq
      rw [hs] at hlen
      simp at hlen
    | cons x rest =>
      have hlen : rest.length = p := by
        have h := s.length_eq
        rw [hs, List.length_cons] at h
        omega
      have hpd_all : PairwiseDistinct (x :: rest) := by
        rw [← hs]; exact s.distinct
      cases hpd_all with
      | cons hne hpd_rest =>
        let tail : Code p c := ⟨rest, hlen, hpd_rest⟩
        simp only [allCodes, mem_flatMapList]
        refine ⟨tail, ih tail, ?_⟩
        rw [mem_extendCode]
        refine ⟨x, mem_finList x, ?_, hs⟩
        apply inList_eq_false_iff.mpr
        intro hx
        exact hne x hx rfl

theorem distinct_extendCode {p c : Nat} (tail : Code p c) (cand : List (Symbol c))
    (hcand : PairwiseDistinct cand) :
    PairwiseDistinct (extendCode tail cand) := by
  induction hcand with
  | nil => exact .nil
  | @cons x xs hne _ ih =>
    simp only [extendCode]
    split
    · refine .cons ?_ ih
      intro g hg heq
      let ⟨z, hz, _, hgsyms⟩ := (mem_extendCode tail xs g).mp hg
      have hxz : x = z := by
        have h1 : x :: tail.syms = g.syms := congrArg Code.syms heq
        rw [hgsyms] at h1
        exact (List.cons.inj h1).1
      exact hne z hz hxz
    · exact ih

/-- **Distinctness of `allCodes`**: No valid code is enumerated more than once. -/
theorem distinct_allCodes (p c : Nat) : PairwiseDistinct (allCodes p c) := by
  induction p with
  | zero =>
    exact .cons (fun _ hy => nomatch hy) .nil
  | succ p ih =>
    simp only [allCodes]
    apply pairwiseDistinct_flatMapList _ _ ih
    · intro tail _
      exact distinct_extendCode tail (finList c) (distinct_finList c)
    · intro t₁ _ t₂ _ ht12 b₁ hb₁ b₂ hb₂ hb12
      let ⟨x₁, _, _, hs₁⟩ := (mem_extendCode t₁ (finList c) b₁).mp hb₁
      let ⟨x₂, _, _, hs₂⟩ := (mem_extendCode t₂ (finList c) b₂).mp hb₂
      have hbs : b₁.syms = b₂.syms := congrArg Code.syms hb12
      rw [hs₁, hs₂] at hbs
      exact ht12 (Code.ext (List.cons.inj hbs).2)

/-! ### Exact Secret Count `P(c, p) = c! / (c - p)!` -/

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Falling factorial `P(c, p) = c * (c - 1) * ... * (c - p + 1)`. -/
def permCount : Nat → Nat → Nat
  | _, 0 => 1
  | c, p + 1 => (c - p) * permCount c p

theorem permCount_eq_zero_of_gt {p c : Nat} (hgt : c < p) : permCount c p = 0 := by
  induction p with
  | zero => omega
  | succ p ih =>
    simp only [permCount]
    by_cases hcp : c ≤ p
    · have h0 : c - p = 0 := by omega
      simp [h0]
    · have hlt : c < p := by omega
      omega

/-- Algebraic verification of `P(c, p) * (c - p)! = c!` whenever `p ≤ c`. -/
theorem permCount_mul_factorial {p c : Nat} (hpc : p ≤ c) :
    permCount c p * factorial (c - p) = factorial c := by
  induction p with
  | zero =>
    simp [permCount]
  | succ p ih =>
    simp only [permCount]
    have hpc' : p ≤ c := by omega
    have hstep : c - p = (c - (p + 1)) + 1 := by omega
    have hfac : factorial (c - p) = (c - p) * factorial (c - (p + 1)) := by
      rw [hstep, factorial]
    have hassoc : (c - p) * permCount c p * factorial (c - (p + 1)) =
        permCount c p * ((c - p) * factorial (c - (p + 1))) := by
      rw [Nat.mul_comm (c - p) (permCount c p), Nat.mul_assoc]
    rw [hassoc, ← hfac]
    exact ih hpc'

theorem length_extendCode_add_count {p c : Nat} (tail : Code p c) (cand : List (Symbol c)) :
    (extendCode tail cand).length + countMatching (fun x => inList x tail.syms) cand =
      cand.length := by
  induction cand with
  | nil => rfl
  | cons x xs ih =>
    by_cases hin : inList x tail.syms = false
    · simp [extendCode, countMatching, hin]
      omega
    · have htrue : inList x tail.syms = true := by
        cases hval : inList x tail.syms <;> simp_all
      simp [extendCode, countMatching, hin, htrue]
      omega

theorem code_le_alphabet {p c : Nat} (s : Code p c) : p ≤ c := by
  have hcnt := countMatching_inList_eq_length (distinct_finList c) s.distinct
    (fun y _ => mem_finList y)
  have hpart := length_extendCode_add_count s (finList c)
  rw [hcnt, s.length_eq, length_finList] at hpart
  omega

theorem length_extendCode_finList {p c : Nat} (tail : Code p c) :
    (extendCode tail (finList c)).length = c - p := by
  have hcnt := countMatching_inList_eq_length (distinct_finList c) tail.distinct
    (fun y _ => mem_finList y)
  have hpart := length_extendCode_add_count tail (finList c)
  rw [hcnt, tail.length_eq, length_finList] at hpart
  omega

/-- **Secret Count Theorem**: `(allCodes p c).length = P(c, p)`. -/
theorem length_allCodes (p c : Nat) : (allCodes p c).length = permCount c p := by
  induction p with
  | zero =>
    rfl
  | succ p ih =>
    simp only [allCodes, permCount]
    rw [length_flatMapList_const _ _ (c - p) (fun tail _ => length_extendCode_finList tail)]
    rw [ih]

/-- Corollary: When `p ≤ c`, `(allCodes p c).length * (c - p)! = c!`. -/
theorem length_allCodes_mul_factorial {p c : Nat} (hpc : p ≤ c) :
    (allCodes p c).length * factorial (c - p) = factorial c := by
  rw [length_allCodes]
  exact permCount_mul_factorial hpc

end ABVerify
