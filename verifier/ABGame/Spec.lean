import Init

namespace ABGame

abbrev Symbol (c : Nat) := Fin c

/-- The same type is used for secrets and guesses. -/
abbrev Code (p c : Nat) := {xs : List (Symbol c) // xs.length = p ∧ xs.Nodup}

abbrev Feedback := Nat × Nat

def feedback (g s : Code p c) : Feedback :=
  let a := (g.val.zip s.val).countP (fun (x, y) => x == y)
  let common := g.val.countP (fun x => s.val.contains x)
  (a, common - a)

abbrev History (p c : Nat) := List (Code p c × Feedback)

/-- A policy may use every previous legal guess and its reply. -/
abbrev Strategy (p c : Nat) := History p c → Code p c

def solvesFrom (strategy : Strategy p c) (history : History p c)
    (secret : Code p c) : Nat → Prop
  | 0 => False
  | k + 1 =>
    let g := strategy history
    if g = secret then True
    else solvesFrom strategy (history ++ [(g, feedback g secret)]) secret k

def solvesWithin (strategy : Strategy p c) (secret : Code p c) (k : Nat) : Prop :=
  solvesFrom strategy [] secret k

def Upper (p c k : Nat) : Prop :=
  ∃ strategy : Strategy p c, ∀ secret, solvesWithin strategy secret k

def Lower (p c k : Nat) : Prop :=
  ∀ strategy : Strategy p c, ∃ secret, ¬ solvesWithin strategy secret k

theorem lower_iff_not_upper : Lower p c k ↔ ¬ Upper p c k := by
  classical
  simp [Lower, Upper]

theorem solvesFrom_mono (strategy : Strategy p c) (history : History p c)
    (secret : Code p c) (h : solvesFrom strategy history secret k) :
    solvesFrom strategy history secret (k + 1) := by
  induction k generalizing history with
  | zero => exact False.elim h
  | succ k ih =>
    by_cases same : strategy history = secret
    · simp [solvesFrom, same]
    · simp only [solvesFrom, if_neg same] at h ⊢
      exact ih _ h

theorem upper_mono (hle : k ≤ l) (h : Upper p c k) : Upper p c l := by
  obtain ⟨strategy, hs⟩ := h
  refine ⟨strategy, fun secret => ?_⟩
  induction hle with
  | refl => exact hs secret
  | step _ ih => exact solvesFrom_mono strategy [] secret ih

private theorem least_budget {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hP⟩ := smaller
      exact ih j hj hP
    · exact ⟨n, hn, fun j hP => Nat.le_of_not_gt (fun hj => smaller ⟨j, hj, hP⟩)⟩

/-- For valid games the upper-budget set is nonempty. -/
noncomputable def optimalWorstCase (p c : Nat) : Nat := by
  classical
  exact if h : ∃ k, Upper p c k then
    Classical.choose (least_budget h.choose h.choose_spec) else 0

noncomputable abbrev AB := optimalWorstCase

theorem optimal_spec (h : ∃ k, Upper p c k) :
    Upper p c (AB p c) ∧ ∀ j, Upper p c j → AB p c ≤ j := by
  classical
  simpa [optimalWorstCase, h] using
    (Classical.choose_spec (least_budget h.choose h.choose_spec))

theorem ab_le (upper : Upper p c k) : AB p c ≤ k :=
  (optimal_spec ⟨k, upper⟩).2 k upper

theorem ab_eq_of_bounds (hk : 0 < k) (upper : Upper p c k) (lower : Lower p c (k - 1)) :
    AB p c = k := by
  classical
  apply Nat.le_antisymm (ab_le upper)
  by_cases enough : k ≤ AB p c
  · exact enough
  · have small : AB p c ≤ k - 1 := by omega
    exact False.elim ((lower_iff_not_upper.mp lower)
      (upper_mono small (optimal_spec ⟨k, upper⟩).1))

/-- Enumeration independent of the searcher. -/
def words (c : Nat) : Nat → List (List (Symbol c))
  | 0 => [[]]
  | n + 1 => (List.finRange c).flatMap (fun x => (words c n).map (x :: ·))

theorem mem_words (xs : List (Symbol c)) : xs ∈ words c p ↔ xs.length = p := by
  induction p generalizing xs with
  | zero => simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs => simp [words, ih]

def allCodes (p c : Nat) : List (Code p c) :=
  (words c p).attach.filterMap fun ⟨xs, hw⟩ =>
    if hd : xs.Nodup then some ⟨xs, (mem_words xs).mp hw, hd⟩ else none

theorem mem_allCodes (code : Code p c) : code ∈ allCodes p c := by
  refine List.mem_filterMap.mpr ?_
  let item : {xs // xs ∈ words c p} := ⟨code.val, (mem_words _).mpr code.property.1⟩
  exact ⟨item, List.mem_attach .., by simp [item, code.property.2]⟩

private theorem sequentialSolves (codes : List (Code p c)) (fallback secret : Code p c)
    (history : History p c)
    (hit : ∃ i, history.length ≤ i ∧ i < history.length + k ∧ codes[i]? = some secret) :
    solvesFrom (fun h => codes[h.length]?.getD fallback) history secret k := by
  induction k generalizing history with
  | zero => obtain ⟨i, hi, hj, _⟩ := hit; omega
  | succ k ih =>
    let guess := codes[history.length]?.getD fallback
    by_cases same : guess = secret
    · simp [solvesFrom, show codes[history.length]?.getD fallback = secret from same]
    · change solvesFrom (fun h => codes[h.length]?.getD fallback) history secret (k + 1)
      simp only [solvesFrom, show codes[history.length]?.getD fallback ≠ secret from same, if_false]
      obtain ⟨i, hi, hj, hcode⟩ := hit
      have later : history.length < i := by
        by_cases closer : i ≤ history.length
        · have eq : history.length = i := Nat.le_antisymm hi closer
          exact False.elim (same (by simp [guess, eq, hcode]))
        · omega
      apply ih
      exact ⟨i, by simp; omega, by simp; omega, hcode⟩

def firstCode (h : p ≤ c) : Code p c :=
  let embed := fun i : Fin p => Fin.castLE h i
  ⟨(List.finRange p).map embed, by simp, by
    exact List.Pairwise.map embed (fun a b different eq =>
      different (Fin.ext (by
        simpa only [embed, Fin.val_castLE] using congrArg (fun x : Fin c => x.val) eq)))
      (List.nodup_finRange p)⟩

theorem upper_exists (h : p ≤ c) : Upper p c (allCodes p c).length := by
  refine ⟨fun hist => (allCodes p c)[hist.length]?.getD (firstCode h), fun secret => ?_⟩
  apply sequentialSolves
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp (mem_allCodes secret)
  exact ⟨i, by simp, by simpa using hi, by simp [hi, eq]⟩

end ABGame
