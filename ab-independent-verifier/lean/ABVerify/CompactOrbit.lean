import ABVerify.LowerChecker

namespace ABVerify

/-- A raw symmetry witness for one legal guess in a compact orbit-coverage table. -/
structure RawOrbitWitness where
  repIdx : Nat
  rawPi : List Nat
  rawTau : List Nat
  deriving Repr

/-- Check that a raw permutation pair fixes the supplied history and maps a listed
representative guess to the corresponding legal guess. -/
def checkOrbitWitness {p c : Nat} (h : History p c) (reps : List (Code p c))
    (g : Code p c) (w : RawOrbitWitness) : Bool :=
  match reps[w.repIdx]?, parsePerm p w.rawPi, parsePerm c w.rawTau with
  | some r, some pi, some tau =>
      decide (mapHistorySym (pi, tau) h = h) &&
        decide (applySym (pi, tau) r = g)
  | _, _, _ => false

/-- The witness table is aligned with the complete legal-guess enumeration. The checker
validates every witness and requires one entry per legal guess. -/
def checkOrbitCoverageTable {p c : Nat} (h : History p c)
    (reps : List (Code p c)) (ws : List RawOrbitWitness) : Bool :=
  decide (ws.length = (allCodes p c).length) &&
    allBool (fun pair : Code p c × RawOrbitWitness =>
      checkOrbitWitness h reps pair.1 pair.2) ((allCodes p c).zip ws)

theorem exists_mem_zip_of_mem {α β : Type} {xs : List α} {ys : List β} {x : α}
    (hlen : xs.length = ys.length) (hx : x ∈ xs) :
    ∃ y, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj (by simpa using hlen)
      simp only [List.mem_cons] at hx
      rcases hx with heq | hx
      · subst x
        exact ⟨b, by simp⟩
      · obtain ⟨y, hy⟩ := ih hlen' hx
        exact ⟨y, by simp [hy]⟩

theorem checkOrbitWitness_true {p c : Nat} {h : History p c}
    {reps : List (Code p c)} {g : Code p c} {w : RawOrbitWitness}
    (hok : checkOrbitWitness h reps g w = true) :
    ∃ r ∈ reps, ∃ γ : GameSym p c,
      mapHistorySym γ h = h ∧ applySym γ r = g := by
  unfold checkOrbitWitness at hok
  cases hidx : reps[w.repIdx]? with
  | none => simp [hidx] at hok
  | some r =>
    cases hpi : parsePerm p w.rawPi with
    | none => simp [hidx, hpi] at hok
    | some pi =>
      cases htau : parsePerm c w.rawTau with
      | none => simp [hidx, hpi, htau] at hok
      | some tau =>
        simp only [hidx, hpi, htau, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨hfixed, hmap⟩
        exact ⟨r, getElem?_mem hidx, (pi, tau), hfixed, hmap⟩

theorem checkOrbitCoverageTable_sound {p c : Nat} {h : History p c}
    {reps : List (Code p c)} {ws : List RawOrbitWitness}
    (hok : checkOrbitCoverageTable h reps ws = true) :
    ∀ g ∈ allCodes p c,
      ∃ r ∈ reps, ∃ γ : GameSym p c,
        mapHistorySym γ h = h ∧ applySym γ r = g := by
  unfold checkOrbitCoverageTable at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hlen, hall⟩
  have hentries := allBool_eq_true_iff.mp hall
  intro g hg
  obtain ⟨w, hzip⟩ := exists_mem_zip_of_mem hlen.symm hg
  exact checkOrbitWitness_true (hentries (g, w) hzip)

/-- Parse a compact pair of raw position and symbol permutations. -/
def parseRawGameSym {p c : Nat} (raw : List Nat × List Nat) : Option (GameSym p c) :=
  match parsePerm p raw.1, parsePerm c raw.2 with
  | some pi, some tau => some (pi, tau)
  | _, _ => none

/-- Check that every raw symmetry row is a genuine pair of permutations. -/
def checkRawGameSymTable {p c : Nat} (raws : List (List Nat × List Nat)) : Bool :=
  allBool (fun raw => match parseRawGameSym (p := p) (c := c) raw with
    | some _ => true
    | none => false) raws

theorem allBool_append {α : Type} (pred : α → Bool) (xs ys : List α) :
    allBool pred (xs ++ ys) = (allBool pred xs && allBool pred ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (pred x && allBool pred (xs ++ ys)) =
      ((pred x && allBool pred xs) && allBool pred ys)
    rw [ih]
    simp [Bool.and_assoc]

theorem checkRawGameSymTable_append {p c : Nat}
    (xs ys : List (List Nat × List Nat)) :
    checkRawGameSymTable (p := p) (c := c) (xs ++ ys) =
      (checkRawGameSymTable (p := p) (c := c) xs &&
        checkRawGameSymTable (p := p) (c := c) ys) := by
  unfold checkRawGameSymTable
  exact allBool_append _ _ _

theorem checkRawGameSymTable_sound {p c : Nat} {raws : List (List Nat × List Nat)}
    (hok : checkRawGameSymTable (p := p) (c := c) raws = true) :
    ∀ raw ∈ raws, ∃ γ : GameSym p c,
      parseRawGameSym (p := p) (c := c) raw = some γ := by
  unfold checkRawGameSymTable at hok
  have hall := allBool_eq_true_iff.mp hok
  intro raw hraw
  have hcheck := hall raw hraw
  unfold parseRawGameSym at hcheck
  cases hpi : parsePerm p raw.1 with
  | none => simp [hpi] at hcheck
  | some pi =>
    cases htau : parsePerm c raw.2 with
    | none => simp [hpi, htau] at hcheck
    | some tau => exact ⟨(pi, tau), by simp [parseRawGameSym, hpi, htau]⟩

/-- A witness referring to a typed Lean symmetry, so a shared symmetry table can be reused
without re-parsing raw permutations for every guess. -/
structure SymOrbitWitness (p c : Nat) where
  repIdx : Nat
  symmetry : GameSym p c

def checkSymOrbitWitness {p c : Nat} (h : History p c) (reps : List (Code p c))
    (g : Code p c) (w : SymOrbitWitness p c) : Bool :=
  match reps[w.repIdx]? with
  | some r =>
      decide (mapHistorySym w.symmetry h = h) &&
        decide (applySym w.symmetry r = g)
  | none => false

def checkSymOrbitCoverageTable {p c : Nat} (h : History p c)
    (reps : List (Code p c)) (ws : List (SymOrbitWitness p c)) : Bool :=
  decide (ws.length = (allCodes p c).length) &&
    allBool (fun pair : Code p c × SymOrbitWitness p c =>
      checkSymOrbitWitness h reps pair.1 pair.2) ((allCodes p c).zip ws)

theorem checkSymOrbitWitness_true {p c : Nat} {h : History p c}
    {reps : List (Code p c)} {g : Code p c} {w : SymOrbitWitness p c}
    (hok : checkSymOrbitWitness h reps g w = true) :
    ∃ r ∈ reps, mapHistorySym w.symmetry h = h ∧ applySym w.symmetry r = g := by
  unfold checkSymOrbitWitness at hok
  cases hidx : reps[w.repIdx]? with
  | none => simp [hidx] at hok
  | some r =>
    simp only [hidx, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hfixed, hmap⟩
    exact ⟨r, getElem?_mem hidx, hfixed, hmap⟩

theorem checkSymOrbitCoverageTable_sound {p c : Nat} {h : History p c}
    {reps : List (Code p c)} {ws : List (SymOrbitWitness p c)}
    (hok : checkSymOrbitCoverageTable h reps ws = true) :
    ∀ g ∈ allCodes p c,
      ∃ r ∈ reps, ∃ γ : GameSym p c,
        mapHistorySym γ h = h ∧ applySym γ r = g := by
  unfold checkSymOrbitCoverageTable at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hlen, hall⟩
  have hentries := allBool_eq_true_iff.mp hall
  intro g hg
  obtain ⟨w, hzip⟩ := exists_mem_zip_of_mem hlen.symm hg
  obtain ⟨r, hr, hfixed, hmap⟩ := checkSymOrbitWitness_true (hentries (g, w) hzip)
  exact ⟨r, hr, w.symmetry, hfixed, hmap⟩

/-- Check an explicit chunk of guess/witness pairs. -/
def checkSymOrbitPairs {p c : Nat} (h : History p c) (reps : List (Code p c))
    (pairs : List (Code p c × SymOrbitWitness p c)) : Bool :=
  allBool (fun pair => checkSymOrbitWitness h reps pair.1 pair.2) pairs

theorem checkSymOrbitPairs_append {p c : Nat} (h : History p c)
    (reps : List (Code p c)) (xs ys : List (Code p c × SymOrbitWitness p c)) :
    checkSymOrbitPairs h reps (xs ++ ys) =
      (checkSymOrbitPairs h reps xs && checkSymOrbitPairs h reps ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (checkSymOrbitWitness h reps x.1 x.2 &&
        checkSymOrbitPairs h reps (xs ++ ys)) =
      ((checkSymOrbitWitness h reps x.1 x.2 && checkSymOrbitPairs h reps xs) &&
        checkSymOrbitPairs h reps ys)
    rw [ih]
    simp [Bool.and_assoc]

theorem checkSymOrbitPairs_sound {p c : Nat} {h : History p c}
    {reps : List (Code p c)} {pairs : List (Code p c × SymOrbitWitness p c)}
    (hok : checkSymOrbitPairs h reps pairs = true) :
    ∀ pair ∈ pairs, ∃ r ∈ reps, ∃ γ : GameSym p c,
      mapHistorySym γ h = h ∧ applySym γ r = pair.1 := by
  unfold checkSymOrbitPairs at hok
  have hall := allBool_eq_true_iff.mp hok
  intro pair hpair
  obtain ⟨r, hr, hfixed, hmap⟩ :=
    checkSymOrbitWitness_true (hall pair hpair)
  exact ⟨r, hr, pair.2.symmetry, hfixed, hmap⟩

end ABVerify
