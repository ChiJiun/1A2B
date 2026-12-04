import ABGame.Checker

namespace ABGame

/-- Moving positions must induce the same permutation on the zipped pairs.
Permuting the two lists independently would not provide the final premise. -/
theorem feedback_of_aligned_perm {g s g' s' : Code p c}
    (hg : g'.val.Perm g.val) (hs : s'.val.Perm s.val)
    (aligned : (g'.val.zip s'.val).Perm (g.val.zip s.val)) :
    feedback g' s' = feedback g s := by
  have common : (g'.val.countP fun x => s'.val.contains x) =
      (g.val.countP fun x => s.val.contains x) := by
    apply hg.countP_congr
    intro x _
    simp only [List.contains_eq_mem, hs.mem_iff]
  simp only [feedback, common, List.Perm.countP_eq _ aligned]

def Code.relabel (f : Symbol c → Symbol c)
    (injective : ∀ {x y}, f x = f y → x = y) (code : Code p c) : Code p c :=
  ⟨code.val.map f, by simpa using code.property.1,
    code.property.2.map f (fun _ _ different eq => different (injective eq))⟩

private theorem zip_relabel (f : Symbol c → Symbol c) (xs ys : List (Symbol c)) :
    (xs.map f).zip (ys.map f) = (xs.zip ys).map (fun (x, y) => (f x, f y)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [ih]

theorem feedback_relabel (f : Symbol c → Symbol c)
    (injective : ∀ {x y}, f x = f y → x = y) (g s : Code p c) :
    feedback (g.relabel f injective) (s.relabel f injective) = feedback g s := by
  have sameEq (x y : Symbol c) : (f x == f y) = (x == y) := by
    by_cases h : x = y
    · simp [h]
    · have hxy : (x == y) = false := by
        cases hbeq : (x == y) with
        | false => rfl
        | true => exact False.elim (h ((beq_iff_eq).mp hbeq))
      have hfx : f x ≠ f y := fun eq => h (injective eq)
      have hfxy : (f x == f y) = false := by
        cases hbeq : (f x == f y) with
        | false => rfl
        | true => exact False.elim (hfx ((beq_iff_eq).mp hbeq))
      rw [hxy, hfxy]
  have sameMem (x : Symbol c) : (s.val.map f).contains (f x) = s.val.contains x := by
    have mem : f x ∈ s.val.map f ↔ x ∈ s.val := by
      constructor
      · intro h
        obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
        simpa only [injective eq] using hy
      · intro h
        exact List.mem_map.mpr ⟨x, h, rfl⟩
    simp only [List.contains_eq_mem, mem]
  have exactCount : (g.val.zip s.val).countP (fun (x, y) => f x == f y) =
      (g.val.zip s.val).countP (fun (x, y) => x == y) := by
    apply List.countP_congr
    rintro ⟨x, y⟩ _
    simp only [sameEq]
  simp only [feedback, Code.relabel, zip_relabel, List.countP_map, Function.comp_def,
    exactCount, sameMem]

private theorem exact_eq_length_iff {c : Nat} (xs ys : List (Symbol c))
    (hlen : xs.length = ys.length) :
    (xs.zip ys).countP (fun (x, y) => x == y) = xs.length ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have tailLen : xs.length = ys.length := by simpa using hlen
      by_cases same : x = y
      · subst y
        simpa [List.countP_cons] using ih ys tailLen
      · have hxy : (x == y) = false := by
          cases hbeq : (x == y) with
          | false => rfl
          | true => exact False.elim (same ((beq_iff_eq).mp hbeq))
        have bounded := List.countP_le_length
          (p := fun pair : Symbol c × Symbol c => pair.1 == pair.2)
          (l := xs.zip ys)
        simp only [List.length_zip, tailLen, Nat.min_self] at bounded
        simp [List.countP_cons, hxy, same]
        omega

theorem feedback_self (g : Code p c) : feedback g g = (p, 0) := by
  have hexact := (exact_eq_length_iff g.val g.val rfl).mpr rfl
  have hcommon : (g.val.countP fun x => g.val.contains x) = g.val.length :=
    List.countP_eq_length.mpr (fun _ h => List.contains_iff_mem.mpr h)
  simp only [feedback, hexact, hcommon, g.property.1, Nat.sub_self]

theorem feedback_win_iff (g s : Code p c) : feedback g s = (p, 0) ↔ g = s := by
  constructor
  · intro h
    have exactCount := congrArg Prod.fst h
    change (g.val.zip s.val).countP (fun (x, y) => x == y) = p at exactCount
    have exactCountLen : (g.val.zip s.val).countP (fun (x, y) => x == y) = g.val.length := by
      omega
    apply Subtype.ext
    exact (exact_eq_length_iff g.val s.val
      (g.property.1.trans s.property.1.symm)).mp exactCountLen
  · rintro rfl
    exact feedback_self g

end ABGame
