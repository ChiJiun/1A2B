import ABGame.Symmetry
import ABGame.TreeFile

namespace ABGame

/-! ## Fast Bitmask Feedback and Distinct-Reply Primitives (Pure-Kernel Soundness) -/

def bit64 (k : Nat) : UInt64 :=
  (1 : UInt64) <<< k.toUInt64

theorem bit64_toNat {k : Nat} (hk : k < 64) : (bit64 k).toNat = 2 ^ k := by
  unfold bit64
  rw [UInt64.toNat_shiftLeft]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hk' : k.toUInt64.toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))
  rw [h1, hk', Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.one_mul]
  have hpow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  exact Nat.mod_eq_of_lt hpow

theorem and_bit64_eq_zero_iff {m : UInt64} {k : Nat} (hk : k < 64) :
    ((m &&& bit64 k) == 0) = !m.toNat.testBit k := by
  have htoNat : (m &&& bit64 k).toNat = m.toNat &&& 2 ^ k := by
    rw [UInt64.toNat_and, bit64_toNat hk]
  have hzero : (m &&& bit64 k = 0) ↔ (m.toNat &&& 2 ^ k = 0) := by
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      simpa [htoNat] using this
    · intro h
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (m &&& bit64 k).toNat = 0
      rw [htoNat, h]
  have htb : (m.toNat &&& 2 ^ k = 0) ↔ m.toNat.testBit k = false := by
    constructor
    · intro h
      have := congrArg (fun n => n.testBit k) h
      simp [Nat.testBit_and] at this
      exact this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hik : k = i
      · subst hik; simp [h]
      · simp [hik]
  cases hbit : m.toNat.testBit k
  · have hEq : m &&& bit64 k = 0 := hzero.mpr (htb.mpr hbit)
    simp [hEq]
  · have hNe : m &&& bit64 k ≠ 0 := fun h => by
      have := htb.mp (hzero.mp h)
      rw [hbit] at this
      contradiction
    simp [beq_eq_false_iff_ne.mpr hNe]

theorem and_bit64_ne_zero_iff {m : UInt64} {k : Nat} (hk : k < 64) :
    ((m &&& bit64 k) != 0) = m.toNat.testBit k := by
  have h := and_bit64_eq_zero_iff (m := m) hk
  simp only [bne, h, Bool.not_not]

def symMask64 {c : Nat} (xs : List (Symbol c)) : UInt64 :=
  xs.foldl (fun m x => m ||| bit64 x.val) 0

private theorem symMask64_foldl_testBit {c : Nat} (hc : c ≤ 64)
    (xs : List (Symbol c)) (acc : UInt64) (y : Symbol c) :
    (xs.foldl (fun m x => m ||| bit64 x.val) acc).toNat.testBit y.val =
      (acc.toNat.testBit y.val || xs.contains y) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.contains_cons]
    rw [ih]
    rw [UInt64.toNat_or, Nat.testBit_or, bit64_toNat (Nat.lt_of_lt_of_le x.isLt hc),
      Nat.testBit_two_pow]
    have heq : (decide (x.val = y.val)) = (y == x) := by
      by_cases h : x.val = y.val
      · have hfin : y = x := Fin.ext h.symm
        simp [h, hfin]
      · have hne : y ≠ x := fun hfin => h (congrArg Fin.val hfin).symm
        simp [h, beq_eq_false_iff_ne.mpr hne]
    rw [heq]
    cases acc.toNat.testBit y.val <;> cases (y == x) <;> cases xs.contains y <;> rfl

theorem symMask64_testBit {c : Nat} (hc : c ≤ 64) (xs : List (Symbol c)) (y : Symbol c) :
    (symMask64 xs).toNat.testBit y.val = xs.contains y := by
  unfold symMask64
  rw [symMask64_foldl_testBit hc]
  simp

theorem symMask64_mem {c : Nat} (hc : c ≤ 64) (xs : List (Symbol c)) (y : Symbol c) :
    ((symMask64 xs &&& bit64 y.val) != 0) = xs.contains y := by
  rw [and_bit64_ne_zero_iff (Nat.lt_of_lt_of_le y.isLt hc), symMask64_testBit hc]

def countExactGo {c : Nat} : List (Symbol c) → List (Symbol c) → Nat → Nat
  | x :: xs, y :: ys, acc => countExactGo xs ys (if x == y then acc + 1 else acc)
  | _, _, acc => acc

theorem countExactGo_eq {c : Nat} (xs ys : List (Symbol c)) (acc : Nat) :
    countExactGo xs ys acc = acc + (xs.zip ys).countP (fun (x, y) => x == y) := by
  induction xs generalizing ys acc with
  | nil => simp [countExactGo]
  | cons x xs ih =>
    cases ys with
    | nil => simp [countExactGo]
    | cons y ys =>
      simp only [countExactGo, List.zip_cons_cons, List.countP_cons]
      rw [ih]
      cases (x == y) <;> simp <;> omega

def countCommonMask64 {c : Nat} (sMask : UInt64) : List (Symbol c) → Nat → Nat
  | [], acc => acc
  | x :: xs, acc =>
    countCommonMask64 sMask xs (if (sMask &&& bit64 x.val) != 0 then acc + 1 else acc)

theorem countCommonMask64_eq {c : Nat} (hc : c ≤ 64) (s : List (Symbol c))
    (g : List (Symbol c)) (acc : Nat) :
    countCommonMask64 (symMask64 s) g acc = acc + g.countP (fun x => s.contains x) := by
  induction g generalizing acc with
  | nil => simp [countCommonMask64]
  | cons x xs ih =>
    simp only [countCommonMask64, List.countP_cons]
    rw [ih, symMask64_mem hc s x]
    cases s.contains x <;> simp <;> omega

def countCommonList {c : Nat} (s : List (Symbol c)) : List (Symbol c) → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => countCommonList s xs (if s.contains x then acc + 1 else acc)

theorem countCommonList_eq {c : Nat} (s g : List (Symbol c)) (acc : Nat) :
    countCommonList s g acc = acc + g.countP (fun x => s.contains x) := by
  induction g generalizing acc with
  | nil => simp [countCommonList]
  | cons x xs ih =>
    simp only [countCommonList, List.countP_cons]
    rw [ih]
    cases s.contains x <;> simp <;> omega

def fastFeedbackGo64 {c : Nat} (sMask : UInt64) :
    List (Symbol c) → List (Symbol c) → Nat → Nat → Feedback
  | x :: xs, y :: ys, a, com =>
    let a' := if x == y then a + 1 else a
    let com' := if (sMask &&& bit64 x.val) != 0 then com + 1 else com
    fastFeedbackGo64 sMask xs ys a' com'
  | _, _, a, com => (a, com - a)

theorem fastFeedbackGo64_eq {c : Nat} (hc : c ≤ 64) (s : List (Symbol c))
    (xs ys : List (Symbol c)) (hlen : xs.length = ys.length) (a com : Nat) :
    fastFeedbackGo64 (symMask64 s) xs ys a com =
      (a + (xs.zip ys).countP (fun (x, y) => x == y),
       (com + xs.countP (fun x => s.contains x)) - (a + (xs.zip ys).countP (fun (x, y) => x == y))) := by
  induction xs generalizing ys a com with
  | nil =>
    cases ys with
    | nil => simp [fastFeedbackGo64]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      simp only [fastFeedbackGo64, List.zip_cons_cons, List.countP_cons]
      rw [symMask64_mem hc s x, ih ys hlen']
      cases (x == y) <;> cases s.contains x <;> simp <;> omega

def fastFeedbackWithMask {p c : Nat} (g s : Code p c) (sMask : UInt64) : Feedback :=
  if c ≤ 64 then fastFeedbackGo64 sMask g.val s.val 0 0
  else
    let a := countExactGo g.val s.val 0
    let common := countCommonList s.val g.val 0
    (a, common - a)

theorem fastFeedbackWithMask_eq {p c : Nat} (g s : Code p c) :
    fastFeedbackWithMask g s (symMask64 s.val) = feedback g s := by
  unfold fastFeedbackWithMask feedback
  split
  · rename_i hc
    rw [fastFeedbackGo64_eq hc s.val g.val s.val (g.property.1.trans s.property.1.symm)]
    simp
  · rw [countExactGo_eq, countCommonList_eq]
    simp

/-- Code paired with its precomputed 64-bit symbol bitmask (proof field erased at runtime). -/
structure MCode (p c : Nat) where
  code : Code p c
  mask : UInt64
  hmask : mask = symMask64 code.val

def mkMCode {p c : Nat} (code : Code p c) : MCode p c :=
  ⟨code, symMask64 code.val, rfl⟩

@[inline] def mfeedback {p c : Nat} (g : Code p c) (s : MCode p c) : Feedback :=
  fastFeedbackWithMask g s.code s.mask

theorem mfeedback_eq {p c : Nat} (g : Code p c) (s : MCode p c) :
    mfeedback g s = feedback g s.code := by
  unfold mfeedback
  rw [s.hmask]
  exact fastFeedbackWithMask_eq g s.code

/-! ## Feedback Bounds and O(1) Bitset Indexing -/

theorem feedback_fst_le {p c : Nat} (g s : Code p c) : (feedback g s).1 ≤ p := by
  unfold feedback
  have h1 := List.countP_le_length (p := fun ((x, y) : Symbol c × Symbol c) => x == y) (l := g.val.zip s.val)
  simp only [List.length_zip, g.property.1, s.property.1, Nat.min_self] at h1
  exact h1

theorem feedback_snd_le {p c : Nat} (g s : Code p c) : (feedback g s).2 ≤ p := by
  unfold feedback
  have h1 := List.countP_le_length (p := fun x => s.val.contains x) (l := g.val)
  rw [g.property.1] at h1
  exact Nat.le_trans (Nat.sub_le _ _) h1

@[inline] def fbIndex (p : Nat) (r : Feedback) : Nat :=
  r.1 * (p + 1) + r.2

theorem fbIndex_lt {p : Nat} {r : Feedback} (h1 : r.1 ≤ p) (h2 : r.2 ≤ p) :
    fbIndex p r < (p + 1) * (p + 1) := by
  unfold fbIndex
  have hmul : r.1 * (p + 1) ≤ p * (p + 1) := Nat.mul_le_mul_right (p + 1) h1
  have : p * (p + 1) + (p + 1) = (p + 1) * (p + 1) := by
    rw [Nat.succ_mul]
  omega

theorem fbIndex_inj {p : Nat} {r1 r2 : Feedback} (h1 : r1.2 ≤ p) (h2 : r2.2 ≤ p)
    (heq : fbIndex p r1 = fbIndex p r2) : r1 = r2 := by
  unfold fbIndex at heq
  have hpos : 0 < p + 1 := Nat.succ_pos p
  have hq : r1.1 = r2.1 := by
    have hdiv := congrArg (· / (p + 1)) heq
    rw [Nat.mul_comm r1.1, Nat.mul_comm r2.1, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt (Nat.lt_succ_of_le h1), Nat.div_eq_of_lt (Nat.lt_succ_of_le h2)] at hdiv
    simpa using hdiv
  have hr : r1.2 = r2.2 := by
    rw [hq] at heq
    omega
  exact Prod.ext hq hr

/-! ## Fast O(|T|) Distinct-Reply Counter and Non-Win Reply Collector -/

def fastDistinctGo64 {p c : Nat} (g : Code p c) : List (MCode p c) → UInt64 → Nat → Nat
  | [], _, cnt => cnt
  | s :: ss, seen, cnt =>
    let r := mfeedback g s
    let bit := bit64 (fbIndex p r)
    if (seen &&& bit) == 0 then
      fastDistinctGo64 g ss (seen ||| bit) (cnt + 1)
    else
      fastDistinctGo64 g ss seen cnt

def fastNonWinGo64 {p c : Nat} (g : Code p c) :
    List (MCode p c) → UInt64 → List Feedback → List Feedback
  | [], _, acc => acc.reverse
  | s :: ss, seen, acc =>
    if g == s.code then
      fastNonWinGo64 g ss seen acc
    else
      let r := mfeedback g s
      let bit := bit64 (fbIndex p r)
      if (seen &&& bit) == 0 then
        fastNonWinGo64 g ss (seen ||| bit) (r :: acc)
      else
        fastNonWinGo64 g ss seen acc

def fastCountBranch {p c : Nat} (S : List (MCode p c)) (g : Code p c) (r : Feedback) : Nat :=
  let rec go : List (MCode p c) → Nat → Nat
    | [], acc => acc
    | s :: ss, acc =>
      if g != s.code && mfeedback g s == r then go ss (acc + 1) else go ss acc
  go S 0

theorem fastCountBranch_eq {p c : Nat} (S : List (MCode p c)) (g : Code p c) (r : Feedback) :
    fastCountBranch S g r = (filterBranch (S.map MCode.code) g r).length := by
  unfold fastCountBranch
  suffices ∀ (l : List (MCode p c)) (acc : Nat),
      fastCountBranch.go g r l acc = acc + (filterBranch (l.map MCode.code) g r).length by
    simpa using this S 0
  intro l
  induction l with
  | nil => intro acc; simp [fastCountBranch.go, filterBranch]
  | cons s ss ih =>
    intro acc
    simp only [fastCountBranch.go, List.map_cons, filterBranch, List.filter_cons]
    rw [mfeedback_eq]
    by_cases h : g ≠ s.code ∧ feedback g s.code = r
    · have hb : (g != s.code && feedback g s.code == r) = true := by
        simp [bne_iff_ne, h.1, h.2]
      have hd : decide (g ≠ s.code ∧ feedback g s.code = r) = true := decide_eq_true h
      rw [hb, hd]
      simp only [↓reduceIte, List.length_cons]
      have hih := ih (acc + 1)
      simp only [filterBranch] at hih
      omega
    · have hb : (g != s.code && feedback g s.code == r) = false := by
        cases hc1 : (g != s.code) <;> cases hc2 : (feedback g s.code == r)
        · rfl
        · rfl
        · rfl
        · exfalso
          exact h ⟨bne_iff_ne.mp hc1, beq_iff_eq.mp hc2⟩
      have hd : decide (g ≠ s.code ∧ feedback g s.code = r) = false := decide_eq_false h
      rw [hb, hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih acc

def filterMBranch {p c : Nat} (S : List (MCode p c)) (g : Code p c) (r : Feedback) : List (MCode p c) :=
  S.filter (fun s => g != s.code && mfeedback g s == r)

theorem filterMBranch_map_code {p c : Nat} (S : List (MCode p c)) (g : Code p c) (r : Feedback) :
    (filterMBranch S g r).map MCode.code = filterBranch (S.map MCode.code) g r := by
  induction S with
  | nil => simp [filterMBranch, filterBranch]
  | cons s ss ih =>
    simp only [filterMBranch, filterBranch, List.filter_cons, List.map_cons] at ih ⊢
    rw [mfeedback_eq]
    by_cases h : g ≠ s.code ∧ feedback g s.code = r
    · have hb : (g != s.code && feedback g s.code == r) = true := by
        simp [bne_iff_ne, h.1, h.2]
      have hd : decide (g ≠ s.code ∧ feedback g s.code = r) = true := decide_eq_true h
      rw [hb, hd]
      simp [ih]
    · have hb : (g != s.code && feedback g s.code == r) = false := by
        cases hc1 : (g != s.code) <;> cases hc2 : (feedback g s.code == r)
        · rfl
        · rfl
        · rfl
        · exfalso
          exact h ⟨bne_iff_ne.mp hc1, beq_iff_eq.mp hc2⟩
      have hd : decide (g ≠ s.code ∧ feedback g s.code = r) = false := decide_eq_false h
      rw [hb, hd]
      simp [ih]

def isNonSplittingMBool {p c : Nat} (S : List (MCode p c)) (g : Code p c) (r : Feedback) : Bool :=
  S.all (fun s => g != s.code && mfeedback g s == r)

theorem isNonSplittingMBool_eq {p c : Nat} (S : List (MCode p c)) (g : Code p c) (r : Feedback) :
    isNonSplittingMBool S g r = (S.map MCode.code).all (fun s => decide (g ≠ s ∧ feedback g s = r)) := by
  induction S with
  | nil => simp [isNonSplittingMBool]
  | cons s ss ih =>
    simp only [isNonSplittingMBool, List.all_cons, List.map_cons] at ih ⊢
    rw [mfeedback_eq, ih]
    congr 1
    by_cases h : g ≠ s.code ∧ feedback g s.code = r
    · simp [bne_iff_ne, h.1, h.2]
    · rw [decide_eq_false h]
      cases hc1 : (g != s.code) <;> cases hc2 : (feedback g s.code == r)
      · rfl
      · rfl
      · rfl
      · exfalso
        exact h ⟨bne_iff_ne.mp hc1, beq_iff_eq.mp hc2⟩

def fastCountBranchGt {p c : Nat} (threshold : Nat) (S : List (MCode p c))
    (g : Code p c) (r : Feedback) : Bool :=
  let rec go : List (MCode p c) → Nat → Bool
    | [], acc => decide (threshold < acc)
    | s :: ss, acc =>
      if g != s.code && mfeedback g s == r then
        let acc' := acc + 1
        if threshold < acc' then true else go ss acc'
      else
        go ss acc
  go S 0

theorem fastCountBranchGt_sound {p c : Nat} {threshold : Nat} {S : List (MCode p c)}
    {g : Code p c} {r : Feedback}
    (hok : fastCountBranchGt threshold S g r = true) :
    threshold < (filterBranch (S.map MCode.code) g r).length := by
  unfold fastCountBranchGt at hok
  suffices ∀ (l : List (MCode p c)) (acc : Nat),
      fastCountBranchGt.go threshold g r l acc = true →
      threshold < acc + (filterBranch (l.map MCode.code) g r).length by
    simpa using this S 0 hok
  intro l
  induction l with
  | nil =>
    intro acc h
    simp only [fastCountBranchGt.go, List.map_nil, filterBranch, List.filter_nil, List.length_nil,
      Nat.add_zero] at h ⊢
    exact of_decide_eq_true h
  | cons s ss ih =>
    intro acc h
    simp only [fastCountBranchGt.go] at h
    rw [mfeedback_eq] at h
    simp only [List.map_cons, filterBranch, List.filter_cons]
    by_cases hcond : g ≠ s.code ∧ feedback g s.code = r
    · have hb : (g != s.code && feedback g s.code == r) = true := by
        simp [bne_iff_ne, hcond.1, hcond.2]
      have hd : decide (g ≠ s.code ∧ feedback g s.code = r) = true := decide_eq_true hcond
      rw [hb] at h
      rw [hd]
      simp only [↓reduceIte, List.length_cons] at h ⊢
      by_cases hlt : threshold < acc + 1
      · omega
      · simp only [hlt, ↓reduceIte] at h
        have hih := ih (acc + 1) h
        simp only [filterBranch] at hih
        omega
    · have hb : (g != s.code && feedback g s.code == r) = false := by
        cases hc1 : (g != s.code) <;> cases hc2 : (feedback g s.code == r)
        · rfl
        · rfl
        · rfl
        · exfalso
          exact hcond ⟨bne_iff_ne.mp hc1, beq_iff_eq.mp hc2⟩
      have hd : decide (g ≠ s.code ∧ feedback g s.code = r) = false := decide_eq_false hcond
      rw [hb] at h
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hih := ih acc h
      simp only [filterBranch] at hih
      exact hih

/-! ## Fast Orbit Witness Table (`codeKey`) -/

def codeKey {p c : Nat} (g : Code p c) : Nat :=
  g.val.foldl (fun acc x => acc * c + x.val) 0

end ABGame
