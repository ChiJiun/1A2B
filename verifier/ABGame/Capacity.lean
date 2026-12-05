import ABGame.FastOps

namespace ABGame

/-! ## Section 1: General List, Dedup, and Pigeonhole Lemmas -/

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if as.contains a then dedup as else a :: dedup as

theorem mem_dedup {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    by_cases h : as.contains a
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      have ha : a ∈ as := List.contains_iff_mem.mp h
      exact ⟨fun hx => Or.inr hx, fun hx => hx.elim (fun eq => eq ▸ ha) id⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    by_cases h : as.contains a
    · simp only [h, ↓reduceIte]
      exact ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      have ha : a ∈ as := mem_dedup.mp hmem
      exact h (List.contains_iff_mem.mpr ha)

theorem dedup_eq_self {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) :
    dedup l = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have hnot : as.contains a = false := by
      cases hc : as.contains a
      · rfl
      · exact False.elim (hnd.1 (List.contains_iff_mem.mp hc))
    simp only [dedup, hnot, Bool.false_eq_true, ↓reduceIte, ih hnd.2]

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup :=
  hnd.map f (fun a b hne eq => hne (hinj a b eq))

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun eq => hnd.1 (eq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hlen := ih hnd.2 hsub'
    have herase : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem perm_of_nodup_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons b bs =>
      have : b ∈ ([] : List α) := (hiff b).mpr (by simp)
      simp at this
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    have ha : a ∈ l₂ := (hiff a).mp (by simp)
    have hperm : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha
    have hiff' : ∀ x, x ∈ as ↔ x ∈ l₂.erase a := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        constructor
        · intro hx; exact False.elim (h1.1 hx)
        · intro hx
          have hnd' : (x :: l₂.erase x).Nodup := h2.perm hperm
          rw [List.nodup_cons] at hnd'
          exact False.elim (hnd'.1 hx)
      · rw [List.mem_erase_of_ne hxa, ← hiff x]
        simp [hxa]
    exact (List.Perm.cons a (ih h1.2 (h2.erase a) hiff')).trans hperm.symm

theorem exists_collision_of_not_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hnot : ¬ (l.map f).Nodup) :
    ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ f x = f y := by
  induction l with
  | nil => exact False.elim (hnot (by simp))
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons] at hnot
    by_cases hmem : f a ∈ as.map f
    · obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hne : a ≠ b := fun eq => hnd.1 (eq ▸ hb)
      exact ⟨a, by simp, b, by simp [hb], hne, hfb.symm⟩
    · have hnot' : ¬ (as.map f).Nodup := fun h => hnot ⟨hmem, h⟩
      obtain ⟨x, hx, y, hy, hne, hxy⟩ := ih hnd.2 hnot'
      exact ⟨x, by simp [hx], y, by simp [hy], hne, hxy⟩

private theorem foldl_max_ge_init {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => Nat.max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f a)) (ih (Nat.max init (f a)))

theorem le_foldl_max {α : Type} {l : List α} {f : α → Nat} {init : Nat} {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => Nat.max acc (f y)) init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl hxa =>
      subst hxa
      exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge_init as f _)
    | inr hxs =>
      exact ih hxs

theorem length_le_sum_filter_keys {α β : Type} [DecidableEq β]
    (l : List α) (f : α → β) (keys : List β)
    (hkeys : ∀ x ∈ l, f x ∈ keys) :
    l.length ≤ (keys.map (fun k => (l.filter (fun x => decide (f x = k))).length)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : f a ∈ keys := hkeys a (by simp)
    have hih := ih (fun x hx => hkeys x (by simp [hx]))
    have hstep : ∀ ks : List β,
        (ks.map (fun k => ((a :: as).filter (fun x => decide (f x = k))).length)).sum =
        (ks.map (fun k => if f a = k then 1 else 0)).sum +
        (ks.map (fun k => (as.filter (fun x => decide (f x = k))).length)).sum := by
      intro ks
      induction ks with
      | nil => simp
      | cons k ks' ihk =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihk]
        simp only [List.filter_cons]
        by_cases hfk : f a = k
        · simp [hfk]; omega
        · simp [hfk]; omega
    have hpos : 1 ≤ (keys.map (fun k => if f a = k then 1 else 0)).sum := by
      clear hih hstep ih hkeys
      induction keys with
      | nil => simp at ha
      | cons k ks' ihk =>
        simp only [List.map_cons, List.sum_cons]
        cases List.mem_cons.mp ha with
        | inl h => simp [h]
        | inr h =>
          have := ihk h
          omega
    rw [hstep keys]
    simp only [List.length_cons]
    omega

theorem length_filter_partition {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h : p a <;> simp [h, ih] <;> omega

private theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hndL : l.Nodup)
    (hndF : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hndL
    simp only [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨hndF a (by simp), ?_, ?_⟩
    · exact ih hndL.2 (fun b hb => hndF b (by simp [hb]))
        (fun x hx y hy hne => hdisj x (by simp [hx]) y (by simp [hy]) hne)
    · intro x hx y hy eq
      subst eq
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      have hab : a ≠ b := fun eq => hndL.1 (eq ▸ hb)
      exact hdisj a (by simp) b (by simp [hb]) hab x hx hxb

private theorem nodup_attach_of {α : Type} {l : List α} (hnd : l.Nodup) : l.attach.Nodup := by
  have hmap : l.attach.map Subtype.val = l := by simp
  have h : ∀ (m : List {x // x ∈ l}), (m.map Subtype.val).Nodup → m.Nodup := by
    intro m hm
    induction m with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.nodup_cons] at hm
      rw [List.nodup_cons]
      refine ⟨?_, ih hm.2⟩
      intro hmem
      exact hm.1 (List.mem_map.mpr ⟨a, hmem, rfl⟩)
  exact h l.attach (hmap.symm ▸ hnd)

/-! ## Section 2: Fast Complete Permutation Code Generator -/

def permsFrom {α : Type} [DecidableEq α] (avail : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => avail.flatMap fun x => (permsFrom (avail.erase x) k).map (x :: ·)

theorem mem_permsFrom_iff {α : Type} [DecidableEq α] {avail : List α} (hndA : avail.Nodup) :
    ∀ {k : Nat} {xs : List α},
      xs ∈ permsFrom avail k ↔ xs.length = k ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ avail := by
  intro k
  induction k generalizing avail with
  | zero =>
    intro xs
    cases xs <;> simp [permsFrom]
  | succ k ih =>
    intro xs
    constructor
    · intro hmem
      simp only [permsFrom, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨a, ha, tail, htail, rfl⟩ := hmem
      obtain ⟨hlen, hndT, hsubT⟩ := (ih (hndA.erase a)).mp htail
      have hna : a ∉ tail := by
        intro h
        have hm := hsubT a h
        have hperm : avail.Perm (a :: avail.erase a) := List.perm_cons_erase ha
        have hnd' : (a :: avail.erase a).Nodup := hndA.perm hperm
        rw [List.nodup_cons] at hnd'
        exact hnd'.1 hm
      refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hna, hndT⟩, ?_⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxa => exact hxa ▸ ha
      | inr hxt => exact List.mem_of_mem_erase (hsubT x hxt)
    · rintro ⟨hlen, hnd, hsub⟩
      cases xs with
      | nil => simp at hlen
      | cons a tail =>
        rw [List.nodup_cons] at hnd
        have ha : a ∈ avail := hsub a (by simp)
        have htail : tail ∈ permsFrom (avail.erase a) k := by
          apply (ih (hndA.erase a)).mpr
          refine ⟨by simpa using hlen, hnd.2, ?_⟩
          intro x hx
          have hne : x ≠ a := fun eq => hnd.1 (eq ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
        simp only [permsFrom, List.mem_flatMap, List.mem_map]
        exact ⟨a, ha, tail, htail, rfl⟩

theorem nodup_permsFrom {α : Type} [DecidableEq α] {avail : List α} (hndA : avail.Nodup) :
    ∀ k : Nat, (permsFrom avail k).Nodup := by
  intro k
  induction k generalizing avail with
  | zero => simp [permsFrom]
  | succ k ih =>
    simp only [permsFrom]
    apply nodup_flatMap_of hndA
    · intro a _
      exact nodup_map_of_inj (ih (hndA.erase a)) (fun _ _ eq => (List.cons.inj eq).2)
    · intro a _ b _ hab xs hxa hxb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hxa
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hxb
      exact hab (List.cons.inj heq).1.symm

def fastAllCodes (p c : Nat) : List (Code p c) :=
  (permsFrom (List.finRange c) p).attach.map fun ⟨xs, hx⟩ =>
    let hprop := (mem_permsFrom_iff (List.nodup_finRange c)).mp hx
    ⟨xs, hprop.1, hprop.2.1⟩

theorem mem_fastAllCodes (code : Code p c) : code ∈ fastAllCodes p c := by
  have hx : code.val ∈ permsFrom (List.finRange c) p :=
    (mem_permsFrom_iff (List.nodup_finRange c)).mpr
      ⟨code.property.1, code.property.2, fun x _ => List.mem_finRange x⟩
  simp only [fastAllCodes, List.mem_map]
  exact ⟨⟨code.val, hx⟩, List.mem_attach _ _, rfl⟩

theorem nodup_fastAllCodes (p c : Nat) : (fastAllCodes p c).Nodup := by
  unfold fastAllCodes
  have hnd : (permsFrom (List.finRange c) p).attach.Nodup :=
    nodup_attach_of (nodup_permsFrom (List.nodup_finRange c) p)
  exact nodup_map_of_inj hnd (fun a b eq => Subtype.ext (congrArg (fun x : Code p c => x.val) eq))

theorem nodup_filterBranch {S : List (Code p c)} (hnd : S.Nodup) (g : Code p c) (r : Feedback) :
    (filterBranch S g r).Nodup :=
  hnd.filter _

def fastAllMCodes (p c : Nat) : List (MCode p c) :=
  (fastAllCodes p c).map mkMCode

theorem map_code_fastAllMCodes (p c : Nat) :
    (fastAllMCodes p c).map MCode.code = fastAllCodes p c := by
  simp [fastAllMCodes, mkMCode, List.map_map, Function.comp_def]

def Machine.fastReplay (m : Machine p c) (secret : MCode p c) (node : Option Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    match node with
    | none => false
    | some n =>
      match m.guess n with
      | none => false
      | some g => if g == secret.code then true
        else m.fastReplay secret (m.next n (mfeedback g secret)) k

theorem Machine.fastReplay_eq (m : Machine p c) (secret : MCode p c) (node : Option Nat) (k : Nat) :
    m.fastReplay secret node k = m.replay secret.code node k := by
  induction k generalizing node with
  | zero => rfl
  | succ k ih =>
    cases node with
    | none => rfl
    | some n =>
      simp only [Machine.fastReplay, Machine.replay]
      cases m.guess n with
      | none => rfl
      | some g =>
        by_cases h : g = secret.code
        · simp [h]
        · have hb : (g == secret.code) = false := beq_eq_false_iff_ne.mpr h
          simp only [hb, Bool.false_eq_true, ↓reduceIte, h, mfeedback_eq]
          exact ih _

def Machine.fastCheck (m : Machine p c) (root depth : Nat) : Bool :=
  (fastAllMCodes p c).all (fun s => m.fastReplay s (some root) depth)

theorem Machine.fastCheck_sound (m : Machine p c) (root depth : Nat) (fallback : Code p c)
    (ok : m.fastCheck root depth = true) : Upper p c depth := by
  refine ⟨m.strategy root fallback, fun secret => ?_⟩
  apply m.replay_sound root [] secret fallback depth
  have hmem : mkMCode secret ∈ fastAllMCodes p c :=
    List.mem_map.mpr ⟨secret, mem_fastAllCodes secret, rfl⟩
  have h := List.all_eq_true.mp ok (mkMCode secret) hmem
  simpa [Machine.state, Machine.fastReplay_eq, mkMCode] using h

def fileUpperCheckFast (p c budget : Nat) (data : String) : Bool :=
  match parseTree p c data with
  | none => false
  | some (root, machine) => machine.fastCheck root budget

theorem fileUpperCheckFast_sound (fallback : Code p c) (data : String)
    (ok : fileUpperCheckFast p c budget data = true) : Upper p c budget := by
  unfold fileUpperCheckFast at ok
  split at ok
  · contradiction
  · rename_i root machine _
    exact machine.fastCheck_sound root budget fallback ok

/-! ## Section 3: General No-Split Reduction and Orbit Cover Lemmas -/

theorem Refutable.mono_depth {state : State p c} (g₀ : Code p c) :
    ∀ {k}, Refutable state (k + 1) → Refutable state k
  | 0, h => by
    obtain ⟨r, s, hs, _, _⟩ := h g₀
    exact ⟨s, hs⟩
  | k + 1, h => fun g => by
    obtain ⟨r, hr⟩ := h g
    exact ⟨r, hr.mono_depth g₀⟩

def NonSplitting (state : State p c) (g : Code p c) : Prop :=
  ∃ r, ∀ s, state s → g ≠ s ∧ feedback g s = r

theorem refutable_succ_of_splitting {state : State p c} {k : Nat}
    (hne : ∃ s, state s)
    (hsplit : ∀ g, ¬ NonSplitting state g → ∃ r, Refutable (branch state g r) k) :
    Refutable state (k + 1) := by
  induction k with
  | zero =>
    intro g
    by_cases hns : NonSplitting state g
    · obtain ⟨r, hr⟩ := hns
      obtain ⟨s, hs⟩ := hne
      exact ⟨r, s, hs, hr s hs⟩
    · exact hsplit g hns
  | succ k ih =>
    intro g
    by_cases hns : NonSplitting state g
    · obtain ⟨r, hr⟩ := hns
      obtain ⟨s₀, _⟩ := hne
      have hprev : Refutable state (k + 1) :=
        ih (fun g' hg' =>
          let ⟨r', hr'⟩ := hsplit g' hg'
          ⟨r', hr'.mono_depth s₀⟩)
      exact ⟨r, (refutable_congr (fun s => ⟨fun hs => hs.1, fun hs => ⟨hs, hr s hs⟩⟩)).mpr hprev⟩
    · exact hsplit g hns

theorem Symmetry.nonSplitting_of_image (τ : Symmetry p c) {state : State p c}
    {rep g : Code p c} (heq : τ.act rep = g)
    (hinv : ∀ s, τ.image state s ↔ state s)
    (hns : NonSplitting state rep) : NonSplitting state g := by
  obtain ⟨r, hr⟩ := hns
  refine ⟨r, fun s hs => ?_⟩
  have hsi : state (τ.inv s) := (hinv s).mpr hs
  obtain ⟨hne, hfb⟩ := hr (τ.inv s) hsi
  refine ⟨?_, ?_⟩
  · intro hgs
    apply hne
    rw [← hgs, ← heq, τ.leftInv]
  · rw [← heq]
    simpa only [τ.rightInv, hfb] using τ.preserves rep (τ.inv s)

theorem refutable_succ_of_orbit_cover_or_nonsplit {state representatives : State p c}
    (hne : ∃ s, state s)
    (coverage : ∀ g, ∃ rep, representatives rep ∧ ∃ τ : Symmetry p c,
      τ.act rep = g ∧ ∀ s, τ.image state s ↔ state s)
    (witness : ∀ rep, representatives rep →
      NonSplitting state rep ∨ ∃ r, Refutable (branch state rep r) k) :
    Refutable state (k + 1) := by
  apply refutable_succ_of_splitting hne
  intro g hnotns
  obtain ⟨rep, hrep, τ, heq, hinv⟩ := coverage g
  cases witness rep hrep with
  | inl hns => exact False.elim (hnotns (τ.nonSplitting_of_image heq hinv hns))
  | inr href =>
    obtain ⟨r, hr⟩ := href
    refine ⟨r, ?_⟩
    have moved := (τ.refutable_image (branch state rep r)).mpr hr
    apply (refutable_congr (t := branch state g r) (fun s => ?_)).mp moved
    simpa only [heq, branch, hinv] using τ.branch_image state rep r s

/-! ## Section 4: General Symmetry Constructions -/

def Symmetry.id : Symmetry p c where
  act x := x
  inv x := x
  leftInv _ := rfl
  rightInv _ := rfl
  preserves _ _ := rfl

def Symmetry.comp (τ₁ τ₂ : Symmetry p c) : Symmetry p c where
  act x := τ₁.act (τ₂.act x)
  inv x := τ₂.inv (τ₁.inv x)
  leftInv x := by simp [τ₁.leftInv, τ₂.leftInv]
  rightInv x := by simp [τ₁.rightInv, τ₂.rightInv]
  preserves g s := by rw [τ₁.preserves, τ₂.preserves]

def Symmetry.ofRelabel (f finv : Symbol c → Symbol c)
    (hL : ∀ x, finv (f x) = x) (hR : ∀ x, f (finv x) = x) : Symmetry p c :=
  have hfInj : ∀ {x y}, f x = f y → x = y := fun h => by
    have := congrArg finv h; simpa [hL] using this
  have hfinvInj : ∀ {x y}, finv x = finv y → x = y := fun h => by
    have := congrArg f h; simpa [hR] using this
  { act := Code.relabel f hfInj
    inv := Code.relabel finv hfinvInj
    leftInv := fun x => by
      apply Subtype.ext
      simp [Code.relabel, List.map_map, Function.comp_def, hL]
    rightInv := fun x => by
      apply Subtype.ext
      simp [Code.relabel, List.map_map, Function.comp_def, hR]
    preserves := feedback_relabel f hfInj }

private theorem finRange_map_perm {n : Nat} (π πinv : Fin n → Fin n)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ i, π (πinv i) = i) :
    ((List.finRange n).map π).Perm (List.finRange n) := by
  apply perm_of_nodup_iff
  · exact nodup_map_of_inj (List.nodup_finRange n) (fun a b eq => by
      have := congrArg πinv eq; simpa [hL] using this)
  · exact List.nodup_finRange n
  · intro i
    constructor
    · intro _; exact List.mem_finRange i
    · intro _
      exact List.mem_map.mpr ⟨πinv i, List.mem_finRange _, hR i⟩

private theorem list_eq_finRange_map {α : Type} (l : List α) (hlen : l.length = n) :
    (List.finRange n).map (fun i : Fin n => l[i.val]'(by omega)) = l := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp

private theorem zip_map_finRange {α β : Type} (n : Nat) (f : Fin n → α) (g : Fin n → β) :
    ((List.finRange n).map f).zip ((List.finRange n).map g) =
      (List.finRange n).map (fun i => (f i, g i)) := by
  have h : ∀ (l : List (Fin n)), (l.map f).zip (l.map g) = l.map (fun i => (f i, g i)) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [ih]
  exact h (List.finRange n)

private def posPermAct (π πinv : Fin p → Fin p)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ i, π (πinv i) = i)
    (code : Code p c) : Code p c :=
  let vals := (List.finRange p).map (fun i => code.val[(π i).val]'(by rw [code.property.1]; exact (π i).isLt))
  have hperm : vals.Perm code.val := by
    have h1 := (finRange_map_perm π πinv hL hR).map
      (fun i : Fin p => code.val[i.val]'(by rw [code.property.1]; exact i.isLt))
    simpa only [List.map_map, Function.comp_def, list_eq_finRange_map code.val code.property.1] using h1
  ⟨vals, by simp [vals], (hperm.nodup_iff).mpr code.property.2⟩

def Symmetry.ofPos (π πinv : Fin p → Fin p)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ i, π (πinv i) = i) : Symmetry p c where
  act := posPermAct π πinv hL hR
  inv := posPermAct πinv π hR hL
  leftInv code := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [posPermAct, code.property.1]
    · intro i hi1 hi2
      simp only [posPermAct, List.getElem_map, List.getElem_finRange]
      have hidx : (π (πinv ⟨i, by omega⟩)).val = i := by simp [hR]
      simp [hidx]
  rightInv code := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [posPermAct, code.property.1]
    · intro i hi1 hi2
      simp only [posPermAct, List.getElem_map, List.getElem_finRange]
      have hidx : (πinv (π ⟨i, by omega⟩)).val = i := by simp [hL]
      simp [hidx]
  preserves g s := by
    apply feedback_of_aligned_perm
    · have h1 := (finRange_map_perm π πinv hL hR).map
        (fun i : Fin p => g.val[i.val]'(by rw [g.property.1]; exact i.isLt))
      simpa only [posPermAct, List.map_map, Function.comp_def, list_eq_finRange_map g.val g.property.1] using h1
    · have h1 := (finRange_map_perm π πinv hL hR).map
        (fun i : Fin p => s.val[i.val]'(by rw [s.property.1]; exact i.isLt))
      simpa only [posPermAct, List.map_map, Function.comp_def, list_eq_finRange_map s.val s.property.1] using h1
    · simp only [posPermAct, zip_map_finRange]
      have h1 := (finRange_map_perm π πinv hL hR).map
        (fun i : Fin p => (g.val[i.val]'(by rw [g.property.1]; exact i.isLt),
                           s.val[i.val]'(by rw [s.property.1]; exact i.isLt)))
      have hzip : (List.finRange p).map
          (fun i : Fin p => (g.val[i.val]'(by rw [g.property.1]; exact i.isLt),
                             s.val[i.val]'(by rw [s.property.1]; exact i.isLt))) = g.val.zip s.val := by
        rw [← zip_map_finRange, list_eq_finRange_map g.val g.property.1,
          list_eq_finRange_map s.val s.property.1]
      simpa only [List.map_map, Function.comp_def, hzip] using h1

/-- First-guess transitivity: for any `p ≤ c` and any code `g`, some symmetry maps `firstCode h` to `g`. -/
theorem exists_sym_from_firstCode (h : p ≤ c) (g : Code p c) :
    ∃ τ : Symmetry p c, τ.act (firstCode h) = g := by
  let rest := (List.finRange c).filter (fun x => !g.val.contains x)
  let permList := g.val ++ rest
  have hndRest : rest.Nodup := (List.nodup_finRange c).filter _
  have hdisj : ∀ x ∈ g.val, x ∉ rest := by
    intro x hx hxr
    have hfilt := (List.mem_filter.mp hxr).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hfilt
    exact hfilt hx
  have hndP : permList.Nodup :=
    List.nodup_append.mpr ⟨g.property.2, hndRest, fun a ha b hb eq => hdisj a ha (eq ▸ hb)⟩
  have hmemP : ∀ x : Symbol c, x ∈ permList := by
    intro x
    by_cases hx : x ∈ g.val
    · exact List.mem_append_left rest hx
    · apply List.mem_append_right g.val
      exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [List.contains_eq_mem, hx]⟩
  have hperm : permList.Perm (List.finRange c) :=
    perm_of_nodup_iff hndP (List.nodup_finRange c) (fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmemP x⟩)
  have hlen : permList.length = c := by simpa using hperm.length_eq
  let f : Symbol c → Symbol c := fun i => permList[i.val]'(by omega)
  let finv : Symbol c → Symbol c := fun x =>
    ⟨permList.idxOf x, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hmemP x)) hlen⟩
  have hL : ∀ i, finv (f i) = i := by
    intro i
    apply Fin.ext
    change permList.idxOf permList[i.val] = i.val
    exact hndP.idxOf_getElem i.val (by omega)
  have hR : ∀ x, f (finv x) = x := by
    intro x
    have hidxLt : permList.idxOf x < permList.length := List.idxOf_lt_length_of_mem (hmemP x)
    change permList[permList.idxOf x]'(by omega) = x
    exact List.getElem_idxOf hidxLt
  refine ⟨Symmetry.ofRelabel f finv hL hR, ?_⟩
  apply Subtype.ext
  apply List.ext_getElem
  · simp [Symmetry.ofRelabel, Code.relabel, firstCode, g.property.1]
  · intro i hi1 hi2
    have hip : i < p := by simpa [g.property.1] using hi2
    have hig : i < g.val.length := by omega
    simp only [Symmetry.ofRelabel, Code.relabel, firstCode, List.getElem_map, List.getElem_finRange]
    change permList[i]'(by omega) = g.val[i]
    exact List.getElem_append_left hig

/-- Executable finite bijection on `Fin n` backed by forward/inverse lists. -/
structure FinBijection (n : Nat) where
  fwd : Fin n → Fin n
  inv : Fin n → Fin n
  leftInv : ∀ i, inv (fwd i) = i
  rightInv : ∀ i, fwd (inv i) = i

def mkFinBijection (n : Nat) (fwd bwd : List (Fin n)) : Option (FinBijection n) :=
  let fwdArr := fwd.toArray
  let bwdArr := bwd.toArray
  if hlen : fwdArr.size = n ∧ bwdArr.size = n then
    if hok : (List.finRange n).all (fun i =>
        decide (bwdArr[(fwdArr[i.val]'(by omega)).val]'(by omega) = i ∧
                fwdArr[(bwdArr[i.val]'(by omega)).val]'(by omega) = i)) = true then
      some {
        fwd := fun i => fwdArr[i.val]'(by omega)
        inv := fun i => bwdArr[i.val]'(by omega)
        leftInv := fun i => by
          have := List.all_eq_true.mp hok i (List.mem_finRange i)
          exact (of_decide_eq_true this).1
        rightInv := fun i => by
          have := List.all_eq_true.mp hok i (List.mem_finRange i)
          exact (of_decide_eq_true this).2
      }
    else none
  else none

private def invertFinList (n : Nat) (fwd : List (Fin n)) : List (Fin n) :=
  (List.finRange n).map fun i =>
    let idx := fwd.idxOf i
    if h : idx < n then ⟨idx, h⟩ else ⟨0, Fin.pos i⟩

def allFinBijections (n : Nat) : List (FinBijection n) :=
  (permsFrom (List.finRange n) n).filterMap fun fwd =>
    mkFinBijection n fwd (invertFinList n fwd)

/-- Symbol relabeling component of a `G1` stabilizer element. -/
def g1Relabel {p c : Nat} (h : p ≤ c) (posB : FinBijection p) (extB : FinBijection (c - p))
    (x : Symbol c) : Symbol c :=
  if hx : x.val < p then Fin.castLE h (posB.inv ⟨x.val, hx⟩)
  else ⟨p + (extB.fwd ⟨x.val - p, by omega⟩).val, by omega⟩

def g1RelabelInv {p c : Nat} (h : p ≤ c) (posB : FinBijection p) (extB : FinBijection (c - p))
    (x : Symbol c) : Symbol c :=
  if hx : x.val < p then Fin.castLE h (posB.fwd ⟨x.val, hx⟩)
  else ⟨p + (extB.inv ⟨x.val - p, by omega⟩).val, by omega⟩

private theorem g1Relabel_leftInv {p c : Nat} (h : p ≤ c)
    (posB : FinBijection p) (extB : FinBijection (c - p)) (x : Symbol c) :
    g1RelabelInv h posB extB (g1Relabel h posB extB x) = x := by
  unfold g1Relabel g1RelabelInv
  by_cases hx : x.val < p
  · apply Fin.ext
    simp [hx, posB.rightInv]
  · have hge : ¬ (p + (extB.fwd ⟨x.val - p, by omega⟩).val < p) := by omega
    apply Fin.ext
    simp only [hx, ↓reduceDIte, hge]
    have hfin : (⟨p + (extB.fwd ⟨x.val - p, by omega⟩).val - p, by omega⟩ : Fin (c - p)) =
        extB.fwd ⟨x.val - p, by omega⟩ := Fin.ext (by simp)
    rw [hfin, extB.leftInv]
    change p + (x.val - p) = x.val
    omega

private theorem g1Relabel_rightInv {p c : Nat} (h : p ≤ c)
    (posB : FinBijection p) (extB : FinBijection (c - p)) (x : Symbol c) :
    g1Relabel h posB extB (g1RelabelInv h posB extB x) = x := by
  unfold g1Relabel g1RelabelInv
  by_cases hx : x.val < p
  · apply Fin.ext
    simp [hx, posB.leftInv]
  · have hge : ¬ (p + (extB.inv ⟨x.val - p, by omega⟩).val < p) := by omega
    apply Fin.ext
    simp only [hx, ↓reduceDIte, hge]
    have hfin : (⟨p + (extB.inv ⟨x.val - p, by omega⟩).val - p, by omega⟩ : Fin (c - p)) =
        extB.inv ⟨x.val - p, by omega⟩ := Fin.ext (by simp)
    rw [hfin, extB.rightInv]
    change p + (x.val - p) = x.val
    omega

private theorem g1Relabel_castLE {p c : Nat} (h : p ≤ c)
    (posB : FinBijection p) (extB : FinBijection (c - p)) (i : Fin p) :
    g1Relabel h posB extB (Fin.castLE h i) = Fin.castLE h (posB.inv i) := by
  unfold g1Relabel
  have hlt : (Fin.castLE h i).val < p := i.isLt
  simp only [hlt, ↓reduceDIte]
  congr 1

/-- Build a `G1` stabilizer element from a position bijection on `Fin p` and an unused-symbol bijection on `Fin (c - p)`. -/
def mkG1Sym (h : p ≤ c) (posB : FinBijection p) (extB : FinBijection (c - p)) : Symmetry p c :=
  (Symmetry.ofRelabel (g1Relabel h posB extB) (g1RelabelInv h posB extB)
    (g1Relabel_leftInv h posB extB) (g1Relabel_rightInv h posB extB)).comp
    (Symmetry.ofPos posB.fwd posB.inv posB.leftInv posB.rightInv)

theorem mkG1Sym_fixes_firstCode (h : p ≤ c) (posB : FinBijection p) (extB : FinBijection (c - p)) :
    (mkG1Sym h posB extB).act (firstCode h) = firstCode h := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [mkG1Sym, Symmetry.comp, Symmetry.ofRelabel, Symmetry.ofPos, Code.relabel, posPermAct, firstCode]
  · intro i hi1 hi2
    have hip : i < p := by simpa [firstCode] using hi2
    simp only [mkG1Sym, Symmetry.comp, Symmetry.ofRelabel, Symmetry.ofPos, Code.relabel,
      posPermAct, firstCode, List.getElem_map, List.getElem_finRange]
    rw [g1Relabel_castLE]
    apply Fin.ext
    have harg : (⟨(posB.fwd ⟨i, hip⟩).val, (posB.fwd ⟨i, hip⟩).isLt⟩ : Fin p) = posB.fwd ⟨i, hip⟩ := rfl
    simp only [Fin.val_castLE, Fin.cast_mk, harg, posB.leftInv]

def g1Symmetries (h : p ≤ c) : List (Symmetry p c) :=
  let posBs := allFinBijections p
  let extBs := allFinBijections (c - p)
  posBs.flatMap fun posB => extBs.map fun extB => mkG1Sym h posB extB

theorem g1Symmetries_fixes_firstCode (h : p ≤ c) {τ : Symmetry p c}
    (hmem : τ ∈ g1Symmetries h) : τ.act (firstCode h) = firstCode h := by
  simp only [g1Symmetries, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨posB, _, extB, _, rfl⟩ := hmem
  exact mkG1Sym_fixes_firstCode h posB extB

/-! ## Section 5: Orbit Coverage and Capacity (`m2`, `m3`) Soundness -/

def distinctReplies (T : List (Code p c)) (g : Code p c) : Nat :=
  (dedup (T.map (feedback g))).length

theorem distinctReplies_le_of_sym {T : List (Code p c)} {τ : Symmetry p c}
    (hinv : ∀ s, s ∈ T → τ.inv s ∈ T) (g : Code p c) :
    distinctReplies T (τ.act g) ≤ distinctReplies T g := by
  unfold distinctReplies
  apply nodup_length_le_of_subset (nodup_dedup _)
  intro r hr
  have hmem := mem_dedup.mp hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
  rw [mem_dedup]
  refine List.mem_map.mpr ⟨τ.inv s, hinv s hs, ?_⟩
  simpa only [τ.rightInv] using (τ.preserves g (τ.inv s)).symm

theorem refutable_two_of_distinctReplies_lt {S : List (Code p c)}
    (hnd : S.Nodup)
    (hlt : ∀ g : Code p c, distinctReplies S g < S.length) :
    Refutable (fun s => s ∈ S) 2 := by
  apply refutable_two_of_collisions
  intro g
  have hnotnd : ¬ (S.map (feedback g)).Nodup := by
    intro hmap
    have heq : dedup (S.map (feedback g)) = S.map (feedback g) := dedup_eq_self hmap
    have hlen : distinctReplies S g = S.length := by
      simp [distinctReplies, heq]
    have := hlt g
    omega
  obtain ⟨s, hs, t, ht, hne, hfb⟩ := exists_collision_of_not_nodup_map hnd hnotnd
  have hgs : g ≠ s := by
    intro eq
    subst eq
    have hwin : feedback g t = (p, 0) := hfb.symm.trans (feedback_self g)
    exact hne ((feedback_win_iff g t).mp hwin)
  have hgt : g ≠ t := by
    intro eq
    subst eq
    have hwin : feedback g s = (p, 0) := hfb.trans (feedback_self g)
    exact hne ((feedback_win_iff g s).mp hwin).symm
  exact ⟨s, t, hs, ht, hne, hgs, hgt, hfb⟩

theorem distinctReplies_mono_subset {S T : List (Code p c)}
    (hsub : ∀ s ∈ S, s ∈ T) (g : Code p c) :
    distinctReplies S g ≤ distinctReplies T g := by
  unfold distinctReplies
  apply nodup_length_le_of_subset (nodup_dedup _)
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (mem_dedup.mp hr)
  exact mem_dedup.mpr (List.mem_map.mpr ⟨s, hsub s hs, rfl⟩)

/-! ## Fast Distinct Replies and Non-Win Replies Soundness -/

private def notSeen64 (p : Nat) (seen : UInt64) (r : Feedback) : Bool :=
  (seen &&& bit64 (fbIndex p r)) == 0

private theorem notSeen64_or_same {p : Nat} {seen : UInt64} {r : Feedback}
    (hr1 : r.1 ≤ p) (hr2 : r.2 ≤ p) (hp : (p + 1) * (p + 1) ≤ 64) :
    notSeen64 p (seen ||| bit64 (fbIndex p r)) r = false := by
  have hlt : fbIndex p r < 64 := Nat.lt_of_lt_of_le (fbIndex_lt hr1 hr2) hp
  unfold notSeen64
  rw [and_bit64_eq_zero_iff hlt, UInt64.toNat_or, Nat.testBit_or, bit64_toNat hlt,
    Nat.testBit_two_pow]
  simp

private theorem notSeen64_or_ne {p : Nat} {seen : UInt64} {r q : Feedback}
    (hr1 : r.1 ≤ p) (hr2 : r.2 ≤ p) (hq1 : q.1 ≤ p) (hq2 : q.2 ≤ p)
    (hp : (p + 1) * (p + 1) ≤ 64) (hne : q ≠ r) :
    notSeen64 p (seen ||| bit64 (fbIndex p r)) q = notSeen64 p seen q := by
  have hltR : fbIndex p r < 64 := Nat.lt_of_lt_of_le (fbIndex_lt hr1 hr2) hp
  have hltQ : fbIndex p q < 64 := Nat.lt_of_lt_of_le (fbIndex_lt hq1 hq2) hp
  have hneIdx : fbIndex p r ≠ fbIndex p q := fun heq => hne (fbIndex_inj hr2 hq2 heq).symm
  unfold notSeen64
  rw [and_bit64_eq_zero_iff hltQ, and_bit64_eq_zero_iff hltQ,
    UInt64.toNat_or, Nat.testBit_or, bit64_toNat hltR, Nat.testBit_two_pow]
  simp [hneIdx]

private theorem fastDistinctGo64_eq {p c : Nat} (hp : (p + 1) * (p + 1) ≤ 64)
    (g : Code p c) (T : List (MCode p c)) (seen : UInt64) (cnt : Nat) :
    fastDistinctGo64 g T seen cnt =
      cnt + ((dedup ((T.map MCode.code).map (feedback g))).filter (notSeen64 p seen)).length := by
  induction T generalizing seen cnt with
  | nil => simp [fastDistinctGo64, dedup]
  | cons s ss ih =>
    simp only [fastDistinctGo64, mfeedback_eq, List.map_cons]
    let r := feedback g s.code
    let ls := (ss.map MCode.code).map (feedback g)
    have hr1 : r.1 ≤ p := feedback_fst_le g s.code
    have hr2 : r.2 ≤ p := feedback_snd_le g s.code
    have hlsBounds : ∀ q ∈ dedup ls, q.1 ≤ p ∧ q.2 ≤ p := by
      intro q hq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (mem_dedup.mp hq)
      exact ⟨feedback_fst_le g u, feedback_snd_le g u⟩
    by_cases hns : notSeen64 p seen r = true
    · have hcond : ((seen &&& bit64 (fbIndex p r)) == 0) = true := hns
      change (if ((seen &&& bit64 (fbIndex p r)) == 0) = true then
        fastDistinctGo64 g ss (seen ||| bit64 (fbIndex p r)) (cnt + 1)
        else fastDistinctGo64 g ss seen cnt) =
        cnt + ((dedup (r :: ls)).filter (notSeen64 p seen)).length
      rw [hcond]
      simp only [↓reduceIte]
      rw [ih]
      let seen' := seen ||| bit64 (fbIndex p r)
      have hdedupEq :
          ((dedup (r :: ls)).filter (notSeen64 p seen)).length =
            1 + ((dedup ls).filter (notSeen64 p seen')).length := by
        simp only [dedup]
        by_cases hcont : ls.contains r = true
        · simp only [hcont, ↓reduceIte]
          have hrMem : r ∈ dedup ls := mem_dedup.mpr (List.contains_iff_mem.mp hcont)
          have hperm := List.perm_cons_erase hrMem
          have hlen1 := (hperm.filter (notSeen64 p seen)).length_eq
          have hlen2 := (hperm.filter (notSeen64 p seen')).length_eq
          rw [hlen1, hlen2]
          have hnsSeen' : notSeen64 p seen' r = false := notSeen64_or_same hr1 hr2 hp
          simp only [List.filter_cons, hns, hnsSeen', ↓reduceIte, Bool.false_eq_true, List.length_cons]
          have hndErase : (r :: (dedup ls).erase r).Nodup := (nodup_dedup ls).perm hperm
          rw [List.nodup_cons] at hndErase
          have hfiltEq : ((dedup ls).erase r).filter (notSeen64 p seen) =
              ((dedup ls).erase r).filter (notSeen64 p seen') := by
            apply List.filter_congr
            intro q hq
            have hqMem : q ∈ dedup ls := List.mem_of_mem_erase hq
            have hqNe : q ≠ r := fun eq => hndErase.1 (eq ▸ hq)
            have ⟨hq1, hq2⟩ := hlsBounds q hqMem
            exact (notSeen64_or_ne hr1 hr2 hq1 hq2 hp hqNe).symm
          rw [hfiltEq]; omega
        · simp only [hcont, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hns, List.length_cons]
          have hrNotMem : r ∉ dedup ls := fun hm =>
            hcont (List.contains_iff_mem.mpr (mem_dedup.mp hm))
          have hfiltEq : (dedup ls).filter (notSeen64 p seen) =
              (dedup ls).filter (notSeen64 p seen') := by
            apply List.filter_congr
            intro q hq
            have hqNe : q ≠ r := fun eq => hrNotMem (eq ▸ hq)
            have ⟨hq1, hq2⟩ := hlsBounds q hq
            exact (notSeen64_or_ne hr1 hr2 hq1 hq2 hp hqNe).symm
          rw [hfiltEq]; omega
      rw [hdedupEq]
      change cnt + 1 + ((dedup ls).filter (notSeen64 p seen')).length =
        cnt + (1 + ((dedup ls).filter (notSeen64 p seen')).length)
      omega
    · have hnsF : notSeen64 p seen r = false := by
        cases hv : notSeen64 p seen r
        · rfl
        · exact False.elim (hns hv)
      have hcond : ((seen &&& bit64 (fbIndex p r)) == 0) = false := hnsF
      change (if ((seen &&& bit64 (fbIndex p r)) == 0) = true then
        fastDistinctGo64 g ss (seen ||| bit64 (fbIndex p r)) (cnt + 1)
        else fastDistinctGo64 g ss seen cnt) =
        cnt + ((dedup (r :: ls)).filter (notSeen64 p seen)).length
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [dedup]
      by_cases hcont : ls.contains r = true
      · simp only [hcont, ↓reduceIte]
        rfl
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hnsF]
        rfl

def fastDistinctReplies {p c : Nat} (T : List (MCode p c)) (g : Code p c) : Nat :=
  if (p + 1) * (p + 1) ≤ 64 then fastDistinctGo64 g T 0 0
  else distinctReplies (T.map MCode.code) g

theorem fastDistinctReplies_eq {p c : Nat} (T : List (MCode p c)) (g : Code p c) :
    fastDistinctReplies T g = distinctReplies (T.map MCode.code) g := by
  unfold fastDistinctReplies
  split
  · rename_i hp
    rw [fastDistinctGo64_eq hp]
    have hfilt : (dedup ((T.map MCode.code).map (feedback g))).filter (notSeen64 p 0) =
        dedup ((T.map MCode.code).map (feedback g)) := by
      apply List.filter_eq_self.mpr
      intro q hq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (mem_dedup.mp hq)
      have hlt : fbIndex p (feedback g u) < 64 :=
        Nat.lt_of_lt_of_le (fbIndex_lt (feedback_fst_le g u) (feedback_snd_le g u)) hp
      unfold notSeen64
      rw [and_bit64_eq_zero_iff hlt]
      simp
    rw [hfilt]
    simp [distinctReplies]
  · rfl

private theorem mem_fastNonWinGo64 {p c : Nat} (hp : (p + 1) * (p + 1) ≤ 64)
    (g : Code p c) (T : List (MCode p c)) (seen : UInt64) (acc : List Feedback)
    (hacc : ∀ q, q.1 ≤ p → q.2 ≤ p → (q ∈ acc ↔ seen.toNat.testBit (fbIndex p q) = true))
    {r : Feedback} (hr1 : r.1 ≤ p) (hr2 : r.2 ≤ p) :
    r ∈ fastNonWinGo64 g T seen acc ↔
      r ∈ acc ∨ ∃ s ∈ T, g ≠ s.code ∧ feedback g s.code = r := by
  induction T generalizing seen acc with
  | nil => simp [fastNonWinGo64]
  | cons s ss ih =>
    simp only [fastNonWinGo64]
    by_cases hgs : g = s.code
    · have hb : (g == s.code) = true := beq_iff_eq.mpr hgs
      rw [hb]
      simp only [↓reduceIte]
      rw [ih seen acc hacc]
      constructor
      · rintro (h | ⟨t, ht, hne, hfb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨t, by simp [ht], hne, hfb⟩
      · rintro (h | ⟨t, ht, hne, hfb⟩)
        · exact Or.inl h
        · cases List.mem_cons.mp ht with
          | inl hts => exact False.elim (hne (hgs.trans (congrArg MCode.code hts.symm)))
          | inr hts => exact Or.inr ⟨t, hts, hne, hfb⟩
    · have hb : (g == s.code) = false := beq_eq_false_iff_ne.mpr hgs
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, mfeedback_eq]
      let q := feedback g s.code
      have hq1 : q.1 ≤ p := feedback_fst_le g s.code
      have hq2 : q.2 ≤ p := feedback_snd_le g s.code
      have hltQ : fbIndex p q < 64 := Nat.lt_of_lt_of_le (fbIndex_lt hq1 hq2) hp
      change (r ∈ if ((seen &&& bit64 (fbIndex p q)) == 0) = true then
        fastNonWinGo64 g ss (seen ||| bit64 (fbIndex p q)) (q :: acc)
        else fastNonWinGo64 g ss seen acc) ↔ _
      by_cases hbit : seen.toNat.testBit (fbIndex p q) = false
      · have hzero : ((seen &&& bit64 (fbIndex p q)) == 0) = true := by
          rw [and_bit64_eq_zero_iff hltQ, hbit]; rfl
        rw [hzero]
        simp only [↓reduceIte]
        have hacc' : ∀ w, w.1 ≤ p → w.2 ≤ p →
            (w ∈ q :: acc ↔ (seen ||| bit64 (fbIndex p q)).toNat.testBit (fbIndex p w) = true) := by
          intro w hw1 hw2
          rw [List.mem_cons, hacc w hw1 hw2, UInt64.toNat_or, Nat.testBit_or,
            bit64_toNat hltQ, Nat.testBit_two_pow]
          by_cases hwq : w = q
          · subst hwq; simp
          · have hneIdx : fbIndex p q ≠ fbIndex p w := fun heq => hwq (fbIndex_inj hq2 hw2 heq).symm
            simp [hwq, hneIdx]
        rw [ih (seen ||| bit64 (fbIndex p q)) (q :: acc) hacc']
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | haccR) | ⟨t, ht, hne, hfb⟩)
          · exact Or.inr ⟨s, by simp, hgs, rfl⟩
          · exact Or.inl haccR
          · exact Or.inr ⟨t, by simp [ht], hne, hfb⟩
        · rintro (haccR | ⟨t, ht, hne, hfb⟩)
          · exact Or.inl (Or.inr haccR)
          · cases ht with
            | inl hts => subst hts; exact Or.inl (Or.inl hfb.symm)
            | inr hts => exact Or.inr ⟨t, hts, hne, hfb⟩
      · have hbitT : seen.toNat.testBit (fbIndex p q) = true := by
          cases hv : seen.toNat.testBit (fbIndex p q)
          · exact False.elim (hbit hv)
          · rfl
        have hzero : ((seen &&& bit64 (fbIndex p q)) == 0) = false := by
          rw [and_bit64_eq_zero_iff hltQ, hbitT]; rfl
        rw [hzero]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih seen acc hacc]
        have hqAcc : q ∈ acc := (hacc q hq1 hq2).mpr hbitT
        constructor
        · rintro (haccR | ⟨t, ht, hne, hfb⟩)
          · exact Or.inl haccR
          · exact Or.inr ⟨t, by simp [ht], hne, hfb⟩
        · rintro (haccR | ⟨t, ht, hne, hfb⟩)
          · exact Or.inl haccR
          · cases List.mem_cons.mp ht with
            | inl hts => subst hts; exact Or.inl (hfb ▸ hqAcc)
            | inr hts => exact Or.inr ⟨t, hts, hne, hfb⟩

/-- Non-win replies occurring on `T` under guess `g`. -/
def nonWinReplies (T : List (Code p c)) (g : Code p c) : List Feedback :=
  dedup ((T.filter (fun s => decide (g ≠ s))).map (feedback g))

def fastNonWinReplies {p c : Nat} (T : List (MCode p c)) (g : Code p c) : List Feedback :=
  if (p + 1) * (p + 1) ≤ 64 then fastNonWinGo64 g T 0 []
  else nonWinReplies (T.map MCode.code) g

theorem mem_fastNonWinReplies_of_mem {p c : Nat} {T : List (MCode p c)} {g : Code p c}
    {s : MCode p c} (hs : s ∈ T) (hne : g ≠ s.code) :
    feedback g s.code ∈ fastNonWinReplies T g := by
  unfold fastNonWinReplies
  split
  · rename_i hp
    have hacc : ∀ q, q.1 ≤ p → q.2 ≤ p → (q ∈ ([] : List Feedback) ↔ (0 : UInt64).toNat.testBit (fbIndex p q) = true) := by
      intro q _ _; simp
    exact (mem_fastNonWinGo64 hp g T 0 [] hacc (feedback_fst_le g s.code) (feedback_snd_le g s.code)).mpr
      (Or.inr ⟨s, hs, hne, rfl⟩)
  · unfold nonWinReplies
    rw [mem_dedup]
    exact List.mem_map.mpr ⟨s.code, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨s, hs, rfl⟩, decide_eq_true hne⟩, rfl⟩

/-! ## Fast O(N) Witness-Array Orbit Coverage -/

/-- Compute orbit representatives greedily using an `Array Bool` table;
soundness is verified independently by `coversOrbit`. -/
def orbitReps {p c : Nat} (codes : List (Code p c)) (syms : List (Symmetry p c)) : List (Code p c) := Id.run do
  let sz := c ^ p
  let mut seen : Array Bool := Array.replicate sz false
  let symsArr := syms.toArray
  let mut reps : Array (Code p c) := #[]
  for g in codes do
    let kg := codeKey g
    if !(seen.getD kg false) then
      reps := reps.push g
      for τ in symsArr do
        let k := codeKey (τ.act g)
        if h : k < seen.size then
          seen := seen.set k true
  return reps.toList

/-- Build an untrusted O(1)-lookup orbit witness table mapping `codeKey (τ.act rep)` to `(repIdx, symIdx)`. -/
def buildOrbitWitness {p c : Nat} (symsArr : Array (Symmetry p c))
    (repsArr : Array (Code p c)) : Array (Option (Nat × Nat)) := Id.run do
  let sz := c ^ p
  let mut tbl : Array (Option (Nat × Nat)) := Array.replicate sz none
  let mut ri := 0
  for rep in repsArr do
    let mut si := 0
    for τ in symsArr do
      let k := codeKey (τ.act rep)
      if h : k < tbl.size then
        if tbl[k].isNone then
          tbl := tbl.set k (some (ri, si))
      si := si + 1
    ri := ri + 1
  return tbl

def checkOrbitWitnessEntry {p c : Nat} (tbl : Array (Option (Nat × Nat)))
    (symsArr : Array (Symmetry p c)) (repsArr : Array (Code p c)) (g : Code p c) : Bool :=
  match tbl[codeKey g]? with
  | some (some (ri, si)) =>
    match repsArr[ri]?, symsArr[si]? with
    | some rep, some τ => decide (τ.act rep = g)
    | _, _ => false
  | _ => false

theorem checkOrbitWitnessEntry_sound {p c : Nat} {tbl : Array (Option (Nat × Nat))}
    {syms : List (Symmetry p c)} {reps : List (Code p c)} {g : Code p c}
    (hok : checkOrbitWitnessEntry tbl syms.toArray reps.toArray g = true) :
    ∃ rep ∈ reps, ∃ τ ∈ syms, τ.act rep = g := by
  unfold checkOrbitWitnessEntry at hok
  split at hok
  · rename_i ri si _
    split at hok
    · rename_i rep τ hrep hτ
      have hrepMem : rep ∈ reps := List.mem_toArray.mp (Array.mem_of_getElem? hrep)
      have hτMem : τ ∈ syms := List.mem_toArray.mp (Array.mem_of_getElem? hτ)
      exact ⟨rep, hrepMem, τ, hτMem, of_decide_eq_true hok⟩
    · contradiction
  · contradiction

def coversOrbit {p c : Nat} (codes : List (Code p c)) (syms : List (Symmetry p c))
    (reps : List (Code p c)) : Bool :=
  let symsArr := syms.toArray
  let repsArr := reps.toArray
  let tbl := buildOrbitWitness symsArr repsArr
  codes.all (checkOrbitWitnessEntry tbl symsArr repsArr)

theorem coversOrbit_sound {syms : List (Symmetry p c)} {reps : List (Code p c)}
    (hok : coversOrbit (fastAllCodes p c) syms reps = true) :
    ∀ g : Code p c, ∃ rep ∈ reps, ∃ τ ∈ syms, τ.act rep = g := by
  intro g
  have h := List.all_eq_true.mp hok g (mem_fastAllCodes g)
  exact checkOrbitWitnessEntry_sound h

/-! ## Recomputed Capacities (`m2`, `m3`) with Precomputed Stabilizers and Early Exit -/

def cap2WithMCodes (h : p ≤ c) (mcodes : List (MCode p c)) (reps : List (Code p c))
    (r : Feedback) : Nat :=
  let C := filterMBranch mcodes (firstCode h) r
  reps.foldl (fun acc g => Nat.max acc (fastDistinctReplies C g)) 0

/-- Recomputed 2-step capacity `m2(r)` using orbit representatives `reps`. -/
def cap2WithReps (h : p ≤ c) (reps : List (Code p c)) (r : Feedback) : Nat :=
  cap2WithMCodes h (fastAllMCodes p c) reps r

theorem cap2WithMCodes_eq {h : p ≤ c} {mcodes : List (MCode p c)}
    (hmcodes : mcodes.map MCode.code = fastAllCodes p c)
    (reps : List (Code p c)) (r : Feedback) :
    cap2WithMCodes h mcodes reps r =
      reps.foldl (fun acc g => Nat.max acc (distinctReplies (filterBranch (fastAllCodes p c) (firstCode h) r) g)) 0 := by
  unfold cap2WithMCodes
  have hmap : (filterMBranch mcodes (firstCode h) r).map MCode.code =
      filterBranch (fastAllCodes p c) (firstCode h) r := by
    rw [filterMBranch_map_code, hmcodes]
  have hfun : (fun acc g => Nat.max acc (fastDistinctReplies (filterMBranch mcodes (firstCode h) r) g)) =
      (fun acc g => Nat.max acc (distinctReplies (filterBranch (fastAllCodes p c) (firstCode h) r) g)) := by
    funext acc g
    rw [fastDistinctReplies_eq, hmap]
  dsimp only
  rw [hfun]

theorem Symmetry.mem_firstBranch_iff {h : p ≤ c} {τ : Symmetry p c}
    (hfix : τ.act (firstCode h) = firstCode h) (r : Feedback) (s : Code p c) :
    τ.inv s ∈ filterBranch (fastAllCodes p c) (firstCode h) r ↔
    s ∈ filterBranch (fastAllCodes p c) (firstCode h) r := by
  rw [mem_filterBranch, mem_filterBranch]
  have h1 := τ.branch_image (fun x => x ∈ fastAllCodes p c) (firstCode h) r s
  simp only [Symmetry.image, branch, hfix, mem_fastAllCodes] at h1 ⊢
  exact h1

theorem distinctReplies_le_cap2WithReps (h : p ≤ c)
    {syms : List (Symmetry p c)} {reps : List (Code p c)}
    (hfix : ∀ τ ∈ syms, τ.act (firstCode h) = firstCode h)
    (hcov : coversOrbit (fastAllCodes p c) syms reps = true)
    {S : List (Code p c)} {g₀ : Code p c} {r : Feedback}
    (hsub : ∀ s ∈ S, branch (fun _ => True) g₀ r s)
    (g : Code p c) :
    distinctReplies S g ≤ cap2WithReps h reps r := by
  obtain ⟨σ, hσ⟩ := exists_sym_from_firstCode h g₀
  let C := filterBranch (fastAllCodes p c) (firstCode h) r
  let S' := S.map σ.inv
  have hsubC : ∀ s' ∈ S', s' ∈ C := by
    intro s' hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    have hbr := hsub s hs
    rw [mem_filterBranch]
    refine ⟨mem_fastAllCodes _, ?_, ?_⟩
    · intro eq
      apply hbr.2.1
      rw [← hσ, eq, σ.rightInv]
    · have hpres := σ.preserves (firstCode h) (σ.inv s)
      rw [hσ, σ.rightInv] at hpres
      exact hpres.symm.trans hbr.2.2
  have hstep0 : distinctReplies S g ≤ distinctReplies S' (σ.inv g) := by
    unfold distinctReplies
    apply nodup_length_le_of_subset (nodup_dedup _)
    intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (mem_dedup.mp hq)
    rw [mem_dedup]
    refine List.mem_map.mpr ⟨σ.inv s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    simpa only [σ.rightInv] using (σ.preserves (σ.inv g) (σ.inv s)).symm
  obtain ⟨rep, hrep, τ, hτ, heq⟩ := coversOrbit_sound hcov (σ.inv g)
  have h1 : distinctReplies S' (σ.inv g) ≤ distinctReplies C (σ.inv g) :=
    distinctReplies_mono_subset hsubC (σ.inv g)
  have h2 : distinctReplies C (σ.inv g) ≤ distinctReplies C rep := by
    rw [← heq]
    exact distinctReplies_le_of_sym
      (fun s hs => (Symmetry.mem_firstBranch_iff (hfix τ hτ) r s).mpr hs) rep
  have h3 : distinctReplies C rep ≤ cap2WithReps h reps r := by
    unfold cap2WithReps
    rw [cap2WithMCodes_eq (map_code_fastAllMCodes p c)]
    exact le_foldl_max hrep
  omega

theorem distinctReplies_le_length {T : List (Code p c)} (g : Code p c) :
    distinctReplies T g ≤ T.length := by
  unfold distinctReplies
  have hsub : ∀ r ∈ dedup (T.map (feedback g)), r ∈ T.map (feedback g) :=
    fun _ hr => mem_dedup.mp hr
  have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
  simpa using hle

theorem refutable_two_of_gt_cap2WithReps (h : p ≤ c)
    {syms : List (Symmetry p c)} {reps : List (Code p c)}
    (hfix : ∀ τ ∈ syms, τ.act (firstCode h) = firstCode h)
    (hcov : coversOrbit (fastAllCodes p c) syms reps = true)
    {S : List (Code p c)} {g₀ : Code p c} {r : Feedback}
    (hnd : S.Nodup)
    (hsub : ∀ s ∈ S, branch (fun _ => True) g₀ r s)
    (hgt : cap2WithReps h reps r < S.length) :
    Refutable (fun s => s ∈ S) 2 := by
  apply refutable_two_of_distinctReplies_lt hnd
  intro g
  have hle := distinctReplies_le_cap2WithReps h hfix hcov hsub g
  omega

/-- Precomputed stabilizer orbit representatives for one `G1` representative. -/
structure RepStab (p c : Nat) where
  rep : Code p c
  checkReps : List (Code p c)

def mkRepStabs {p c : Nat} (codes : List (Code p c))
    (g1Syms : List (Symmetry p c)) (g1Reps : List (Code p c)) : List (RepStab p c) :=
  g1Reps.map fun rep =>
    let stab := g1Syms.filter (fun τ => decide (τ.act rep = rep))
    let subReps := orbitReps codes stab
    let checkReps := if coversOrbit codes stab subReps then subReps else codes
    { rep := rep, checkReps := checkReps }

/-- Early-exit maximum of `fastDistinctReplies cell g'` capped at a proven upper bound `upper`. -/
def maxDistinctRepliesCapped {p c : Nat} (upper : Nat) (cell : List (MCode p c)) :
    List (Code p c) → Nat → Nat
  | [], acc => acc
  | g' :: rest, acc =>
    if upper ≤ acc then upper
    else
      let d := fastDistinctReplies cell g'
      let acc' := Nat.max acc d
      if upper ≤ acc' then upper
      else maxDistinctRepliesCapped upper cell rest acc'

private theorem init_le_maxDistinctRepliesCapped {p c : Nat} {upper : Nat}
    {cell : List (MCode p c)} (reps : List (Code p c)) {init : Nat} (hinit : init ≤ upper) :
    init ≤ maxDistinctRepliesCapped upper cell reps init := by
  induction reps generalizing init with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    unfold maxDistinctRepliesCapped
    split
    · exact hinit
    · dsimp only
      split
      · exact hinit
      · rename_i hnot
        have hle : Nat.max init (fastDistinctReplies cell a) ≤ upper := by omega
        exact Nat.le_trans (Nat.le_max_left _ _) (ih hle)

private theorem le_maxDistinctRepliesCapped {p c : Nat} {upper : Nat}
    {cell : List (MCode p c)} {reps : List (Code p c)} {init : Nat} {g' : Code p c}
    (hg : g' ∈ reps) (hupper : fastDistinctReplies cell g' ≤ upper) :
    fastDistinctReplies cell g' ≤ maxDistinctRepliesCapped upper cell reps init := by
  induction reps generalizing init with
  | nil => simp at hg
  | cons a as ih =>
    unfold maxDistinctRepliesCapped
    split
    · exact hupper
    · dsimp only
      split
      · exact hupper
      · rename_i hnot
        cases List.mem_cons.mp hg with
        | inl hga =>
          subst hga
          have hle : Nat.max init (fastDistinctReplies cell g') ≤ upper := by omega
          exact Nat.le_trans (Nat.le_max_right _ _) (init_le_maxDistinctRepliesCapped as hle)
        | inr hgas =>
          exact ih hgas

/-- Fast 3-step capacity term for one `G1` representative using precomputed `RepStab` and `cap2` early exit. -/
def cap3TermFast {p c : Nat} (cap2Lookup : Feedback → Nat)
    (C : List (MCode p c)) (rs : RepStab p c) : Nat :=
  let rep := rs.rep
  let tagged := C.filterMap (fun s =>
    if rep == s.code then none else some (mfeedback rep s, s))
  let qs := fastNonWinReplies C rep
  let winBonus := if C.any (fun s => s.code == rep) then 1 else 0
  let sumNonWin := (qs.map fun q =>
    let cell := tagged.filterMap (fun (fb, s) => if fb == q then some s else none)
    if cell.length ≤ 1 then cell.length
    else
      let upper := Nat.min cell.length (cap2Lookup q)
      maxDistinctRepliesCapped upper cell rs.checkReps 0).sum
  winBonus + sumNonWin

def cap3WithRepStabs {p c : Nat} (h : p ≤ c) (mcodes : List (MCode p c))
    (cap2Lookup : Feedback → Nat) (repStabs : List (RepStab p c)) (r : Feedback) : Nat :=
  let C := filterMBranch mcodes (firstCode h) r
  repStabs.foldl (fun acc rs => Nat.max acc (cap3TermFast cap2Lookup C rs)) 0

def cap3WithReps (h : p ≤ c) (g1Syms : List (Symmetry p c)) (g1Reps : List (Code p c))
    (r : Feedback) : Nat :=
  let codes := fastAllCodes p c
  let mcodes := fastAllMCodes p c
  let repStabs := mkRepStabs codes g1Syms g1Reps
  cap3WithRepStabs h mcodes (cap2WithMCodes h mcodes g1Reps) repStabs r

private theorem tagged_cell_eq_filterMBranch {p c : Nat} (C : List (MCode p c))
    (rep : Code p c) (q : Feedback) :
    (C.filterMap (fun s => if rep == s.code then none else some (mfeedback rep s, s))).filterMap
      (fun (fb, s) => if fb == q then some s else none) = filterMBranch C rep q := by
  induction C with
  | nil => simp [filterMBranch]
  | cons s ss ih =>
    simp only [List.filterMap_cons, filterMBranch, List.filter_cons] at ih ⊢
    by_cases hrep : rep = s.code
    · have hb : (rep == s.code) = true := beq_iff_eq.mpr hrep
      have hne : (rep != s.code) = false := by simp [bne, hb]
      simp only [hb, ↓reduceIte, hne, Bool.false_and, Bool.false_eq_true, ih]
    · have hb : (rep == s.code) = false := beq_eq_false_iff_ne.mpr hrep
      have hne : (rep != s.code) = true := bne_iff_ne.mpr hrep
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hne, Bool.true_and]
      by_cases hfb : mfeedback rep s = q
      · have hfbT : (mfeedback rep s == q) = true := beq_iff_eq.mpr hfb
        simp only [hfbT, ↓reduceIte, ih]
      · have hfbF : (mfeedback rep s == q) = false := beq_eq_false_iff_ne.mpr hfb
        simp only [hfbF, Bool.false_eq_true, ↓reduceIte, ih]

theorem exists_gt_of_sum_lt {α : Type} {l : List α} {f g : α → Nat}
    (hlt : (l.map g).sum < (l.map f).sum) : ∃ x ∈ l, g x < f x := by
  induction l with
  | nil => simp at hlt
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at hlt
    by_cases ha : g a < f a
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨x, hx, hlt'⟩ := ih (by omega)
      exact ⟨x, by simp [hx], hlt'⟩

theorem refutable_three_of_gt_cap3WithRepStabs (h : p ≤ c)
    {mcodes : List (MCode p c)}
    (hmcodes : mcodes.map MCode.code = fastAllCodes p c)
    {g1Syms : List (Symmetry p c)} {g1Reps : List (Code p c)}
    (hfix : ∀ τ ∈ g1Syms, τ.act (firstCode h) = firstCode h)
    (hcov : coversOrbit (fastAllCodes p c) g1Syms g1Reps = true)
    {cap2Lookup : Feedback → Nat}
    (hcap2 : ∀ q, cap2WithReps h g1Reps q ≤ cap2Lookup q)
    {S : List (Code p c)} {g₀ : Code p c} {r : Feedback}
    (hnd : S.Nodup)
    (hsub : ∀ s ∈ S, branch (fun _ => True) g₀ r s)
    (hgt : cap3WithRepStabs h mcodes cap2Lookup (mkRepStabs (fastAllCodes p c) g1Syms g1Reps) r < S.length) :
    Refutable (fun s => s ∈ S) 3 := by
  obtain ⟨σ, hσ⟩ := exists_sym_from_firstCode h g₀
  let codes := fastAllCodes p c
  let CM := filterMBranch mcodes (firstCode h) r
  let C := filterBranch codes (firstCode h) r
  have hCMmap : CM.map MCode.code = C := by
    simp only [CM, C, codes, filterMBranch_map_code, hmcodes]
  let repStabs := mkRepStabs codes g1Syms g1Reps
  let S0 := S.map σ.inv
  have hnd0 : S0.Nodup :=
    nodup_map_of_inj hnd (fun a b eq => by have := congrArg σ.act eq; simpa [σ.rightInv] using this)
  have hsubC0 : ∀ s' ∈ S0, s' ∈ C := by
    intro s' hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    have hbr := hsub s hs
    rw [mem_filterBranch]
    refine ⟨mem_fastAllCodes _, ?_, ?_⟩
    · intro eq
      apply hbr.2.1
      rw [← hσ, eq, σ.rightInv]
    · have hpres := σ.preserves (firstCode h) (σ.inv s)
      rw [hσ, σ.rightInv] at hpres
      exact hpres.symm.trans hbr.2.2
  have href0 : Refutable (fun x => x ∈ S0) 3 := by
    intro g
    obtain ⟨rep, hrep, τ, hτ, heq⟩ := coversOrbit_sound hcov g
    let S' := S0.map τ.inv
    have hnd' : S'.Nodup :=
      nodup_map_of_inj hnd0 (fun a b eq => by have := congrArg τ.act eq; simpa [τ.rightInv] using this)
    have hsubC' : ∀ s' ∈ S', s' ∈ C := by
      intro s' hs'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      exact (Symmetry.mem_firstBranch_iff (hfix τ hτ) r s).mpr (hsubC0 s hs)
    have hlen' : S'.length = S.length := by simp [S', S0]
    let stab := g1Syms.filter (fun τ => decide (τ.act rep = rep))
    let subReps := orbitReps codes stab
    let checkReps := if coversOrbit codes stab subReps then subReps else codes
    let rs : RepStab p c := { rep := rep, checkReps := checkReps }
    have hrsMem : rs ∈ repStabs := List.mem_map.mpr ⟨rep, hrep, rfl⟩
    have hterm_le : cap3TermFast cap2Lookup CM rs ≤ cap3WithRepStabs h mcodes cap2Lookup repStabs r :=
      le_foldl_max hrsMem
    have hgt' : cap3TermFast cap2Lookup CM rs < S'.length :=
      Nat.lt_of_le_of_lt hterm_le (hlen'.symm ▸ hgt)
    -- Partition S' by guess `rep`
    let S_eq := S'.filter (fun s => decide (rep = s))
    let S_ne := S'.filter (fun s => !decide (rep = s))
    have hpart : S'.length = S_eq.length + S_ne.length := length_filter_partition S' _
    have hwin_le : S_eq.length ≤ if CM.any (fun s => s.code == rep) then 1 else 0 := by
      cases hSeq : S_eq with
      | nil => simp
      | cons a as =>
        have ha : a ∈ S_eq := by rw [hSeq]; simp
        have haS : a ∈ S' := (List.mem_filter.mp ha).1
        have haEq : rep = a := of_decide_eq_true (List.mem_filter.mp ha).2
        have hrepC : rep ∈ C := haEq ▸ hsubC' a haS
        rw [← hCMmap] at hrepC
        obtain ⟨sm, hsm, hsmEq⟩ := List.mem_map.mp hrepC
        have hany : CM.any (fun s => s.code == rep) = true :=
          List.any_eq_true.mpr ⟨sm, hsm, beq_iff_eq.mpr hsmEq⟩
        rw [hany]
        simp only [↓reduceIte]
        have hsub1 : ∀ x ∈ S_eq, x ∈ [rep] := by
          intro x hx
          have hxEq : rep = x := of_decide_eq_true (List.mem_filter.mp hx).2
          simp [hxEq]
        have hle := nodup_length_le_of_subset (hnd'.filter _) hsub1
        rw [← hSeq]
        simpa using hle
    let qs := fastNonWinReplies CM rep
    have hkeys : ∀ s ∈ S_ne, feedback rep s ∈ qs := by
      intro s hs
      have hsS : s ∈ S' := (List.mem_filter.mp hs).1
      have hne : rep ≠ s := by
        have h2 := (List.mem_filter.mp hs).2
        simp at h2
        exact h2
      have hsC : s ∈ CM.map MCode.code := hCMmap.symm ▸ hsubC' s hsS
      obtain ⟨sm, hsm, rfl⟩ := List.mem_map.mp hsC
      exact mem_fastNonWinReplies_of_mem hsm hne
    have hne_le : S_ne.length ≤ (qs.map (fun q => (filterBranch S' rep q).length)).sum := by
      have h1 := length_le_sum_filter_keys S_ne (feedback rep) qs hkeys
      have heqLen : ∀ q, (S_ne.filter (fun s => decide (feedback rep s = q))).length =
          (filterBranch S' rep q).length := by
        intro q
        congr 1
        simp only [S_ne, filterBranch, List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases hxr : rep = x <;> by_cases hfb : feedback rep x = q <;> simp [hxr, hfb]
      simpa only [heqLen] using h1
    let tagged := CM.filterMap (fun s =>
      if rep == s.code then none else some (mfeedback rep s, s))
    let boundOf := fun q =>
      let cell := tagged.filterMap (fun (fb, s) => if fb == q then some s else none)
      if cell.length ≤ 1 then cell.length
      else
        let upper := Nat.min cell.length (cap2Lookup q)
        maxDistinctRepliesCapped upper cell checkReps 0
    have hsum_gt : (qs.map boundOf).sum < (qs.map (fun q => (filterBranch S' rep q).length)).sum := by
      have hdef : cap3TermFast cap2Lookup CM rs =
          (if CM.any (fun s => s.code == rep) then 1 else 0) + (qs.map boundOf).sum := rfl
      omega
    obtain ⟨q, _, hqGt⟩ := exists_gt_of_sum_lt hsum_gt
    have href_q : Refutable (fun x => x ∈ filterBranch S' rep q) 2 := by
      apply refutable_two_of_distinctReplies_lt (nodup_filterBranch hnd' rep q)
      intro g'
      have hsubCell : ∀ x ∈ filterBranch S' rep q, x ∈ filterBranch C rep q := by
        intro x hx
        rw [mem_filterBranch] at hx ⊢
        exact ⟨hsubC' x hx.1, hx.2⟩
      have h1 := distinctReplies_mono_subset hsubCell g'
      have hcellEq : tagged.filterMap (fun (fb, s) => if fb == q then some s else none) =
          filterMBranch CM rep q := tagged_cell_eq_filterMBranch CM rep q
      have hcellMap : (filterMBranch CM rep q).map MCode.code = filterBranch C rep q := by
        rw [filterMBranch_map_code, hCMmap]
      have hcellLen : (filterMBranch CM rep q).length = (filterBranch C rep q).length := by
        rw [← hcellMap, List.length_map]
      have hleLen : distinctReplies (filterBranch C rep q) g' ≤ (filterMBranch CM rep q).length := by
        rw [hcellLen]
        exact distinctReplies_le_length g'
      have hleCap2 : distinctReplies (filterBranch C rep q) g' ≤ cap2Lookup q := by
        have hsubBr : ∀ x ∈ filterBranch C rep q, branch (fun _ => True) rep q x := by
          intro x hx
          exact ⟨trivial, ((mem_filterBranch C rep q x).mp hx).2⟩
        exact Nat.le_trans (distinctReplies_le_cap2WithReps h hfix hcov hsubBr g') (hcap2 q)
      have h2 : distinctReplies (filterBranch C rep q) g' ≤ boundOf q := by
        dsimp only [boundOf]
        rw [hcellEq]
        split
        · exact hleLen
        · by_cases hcovStab : coversOrbit codes stab subReps = true
          · have hcr : checkReps = subReps := by simp [checkReps, hcovStab]
            rw [hcr]
            obtain ⟨r', hr', τ', hτ', heq'⟩ := coversOrbit_sound hcovStab g'
            have hτG1 : τ' ∈ g1Syms := (List.mem_filter.mp hτ').1
            have hτRep : τ'.act rep = rep := of_decide_eq_true (List.mem_filter.mp hτ').2
            have hcellInv : ∀ s, s ∈ filterBranch C rep q → τ'.inv s ∈ filterBranch C rep q := by
              intro s hs
              rw [mem_filterBranch] at hs ⊢
              refine ⟨(Symmetry.mem_firstBranch_iff (hfix τ' hτG1) r s).mpr hs.1, ?_, ?_⟩
              · intro eq
                apply hs.2.1
                rw [← hτRep, eq, τ'.rightInv]
              · have hpres := τ'.preserves rep (τ'.inv s)
                rw [hτRep, τ'.rightInv] at hpres
                exact hpres.symm.trans hs.2.2
            have hsymLe : distinctReplies (filterBranch C rep q) g' ≤
                distinctReplies (filterBranch C rep q) r' := by
              rw [← heq']
              exact distinctReplies_le_of_sym hcellInv r'
            have hrUpper : fastDistinctReplies (filterMBranch CM rep q) r' ≤
                Nat.min (filterMBranch CM rep q).length (cap2Lookup q) := by
              rw [fastDistinctReplies_eq, hcellMap]
              have hrLen : distinctReplies (filterBranch C rep q) r' ≤ (filterMBranch CM rep q).length := by
                rw [hcellLen]; exact distinctReplies_le_length r'
              have hrCap : distinctReplies (filterBranch C rep q) r' ≤ cap2Lookup q := by
                have hsubBr : ∀ x ∈ filterBranch C rep q, branch (fun _ => True) rep q x := by
                  intro x hx; exact ⟨trivial, ((mem_filterBranch C rep q x).mp hx).2⟩
                exact Nat.le_trans (distinctReplies_le_cap2WithReps h hfix hcov hsubBr r') (hcap2 q)
              exact Nat.le_min.mpr ⟨hrLen, hrCap⟩
            have hmax := le_maxDistinctRepliesCapped (init := 0) hr' hrUpper
            rw [fastDistinctReplies_eq, hcellMap] at hmax
            exact Nat.le_trans hsymLe hmax
          · have hcr : checkReps = codes := by simp [checkReps, hcovStab]
            rw [hcr]
            have hgUpper : fastDistinctReplies (filterMBranch CM rep q) g' ≤
                Nat.min (filterMBranch CM rep q).length (cap2Lookup q) := by
              rw [fastDistinctReplies_eq, hcellMap]
              exact Nat.le_min.mpr ⟨hleLen, hleCap2⟩
            have hmax := le_maxDistinctRepliesCapped (init := 0) (mem_fastAllCodes g') hgUpper
            rw [fastDistinctReplies_eq, hcellMap] at hmax
            exact hmax
      omega
    have href_br' : Refutable (branch (fun x => x ∈ S') rep q) 2 :=
      (refutable_congr (mem_filterBranch S' rep q)).mp href_q
    refine ⟨q, ?_⟩
    have moved := (τ.refutable_image (branch (fun x => x ∈ S') rep q)).mpr href_br'
    apply (refutable_congr (t := branch (fun x => x ∈ S0) g q) (fun s => ?_)).mp moved
    have hS' : ∀ x, τ.image (fun y => y ∈ S') x ↔ x ∈ S0 := by
      intro x
      simp only [Symmetry.image, S', List.mem_map]
      constructor
      · rintro ⟨y, hy, hyeq⟩
        have hyeq' : y = x := by simpa [τ.rightInv] using congrArg τ.act hyeq
        exact hyeq' ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    simpa only [heq, branch, hS'] using τ.branch_image (fun y => y ∈ S') rep q s
  have himg := (σ.refutable_image (fun x => x ∈ S0)).mpr href0
  apply (refutable_congr (fun s => ?_)).mp himg
  simp only [Symmetry.image, S0, List.mem_map]
  constructor
  · rintro ⟨x, hx, heq⟩
    have heq' : x = s := by simpa [σ.rightInv] using congrArg σ.act heq
    exact heq' ▸ hx
  · intro hs
    exact ⟨s, hs, rfl⟩

theorem refutable_three_of_gt_cap3WithReps (h : p ≤ c)
    {g1Syms : List (Symmetry p c)} {g1Reps : List (Code p c)}
    (hfix : ∀ τ ∈ g1Syms, τ.act (firstCode h) = firstCode h)
    (hcov : coversOrbit (fastAllCodes p c) g1Syms g1Reps = true)
    {S : List (Code p c)} {g₀ : Code p c} {r : Feedback}
    (hnd : S.Nodup)
    (hsub : ∀ s ∈ S, branch (fun _ => True) g₀ r s)
    (hgt : cap3WithReps h g1Syms g1Reps r < S.length) :
    Refutable (fun s => s ∈ S) 3 :=
  refutable_three_of_gt_cap3WithRepStabs h (map_code_fastAllMCodes p c) hfix hcov
    (fun _ => Nat.le_refl _) hnd hsub hgt

/-- Fast exhaustive 2-step refutation check for `D`-lines using O(|S|) bitset distinct-replies. -/
def checkRefutableTwoM (codes : List (Code p c)) (S : List (MCode p c)) : Bool :=
  codes.all fun g =>
    let rem := S.filter (fun s => g != s.code)
    decide (fastDistinctReplies rem g < rem.length)

theorem checkRefutableTwoM_sound {S : List (MCode p c)} (hnd : (S.map MCode.code).Nodup)
    (hok : checkRefutableTwoM (fastAllCodes p c) S = true) :
    Refutable (fun s => s ∈ S.map MCode.code) 2 := by
  apply refutable_two_of_collisions
  intro g
  have h := of_decide_eq_true (List.all_eq_true.mp hok g (mem_fastAllCodes g))
  let remM := S.filter (fun s => g != s.code)
  let rem := (S.map MCode.code).filter (fun s => decide (g ≠ s))
  have hremMap : remM.map MCode.code = rem := by
    suffices ∀ l : List (MCode p c),
        (l.filter (fun s => g != s.code)).map MCode.code =
        (l.map MCode.code).filter (fun s => decide (g ≠ s)) from this S
    intro l
    induction l with
    | nil => simp
    | cons s ss ih =>
      simp only [List.filter_cons, List.map_cons]
      by_cases hne : g ≠ s.code
      · have hb : (g != s.code) = true := bne_iff_ne.mpr hne
        have hd : decide (g ≠ s.code) = true := decide_eq_true hne
        simp only [hb, hd, ↓reduceIte, List.map_cons, ih]
      · have hb : (g != s.code) = false := by
          cases hv : (g != s.code)
          · rfl
          · exact False.elim (hne (bne_iff_ne.mp hv))
        have hd : decide (g ≠ s.code) = false := decide_eq_false hne
        simp only [hb, hd, Bool.false_eq_true, ↓reduceIte, ih]
  have hndRem : rem.Nodup := hnd.filter _
  have hlt : distinctReplies rem g < rem.length := by
    change fastDistinctReplies remM g < remM.length at h
    rw [fastDistinctReplies_eq, hremMap] at h
    have hlen : remM.length = rem.length := by rw [← hremMap, List.length_map]
    omega
  have hnotnd : ¬ (rem.map (feedback g)).Nodup := by
    intro hmap
    have heq := dedup_eq_self hmap
    have hlen : distinctReplies rem g = rem.length := by
      simp [distinctReplies, heq]
    omega
  obtain ⟨s, hs, t, ht, hne, hfb⟩ := exists_collision_of_not_nodup_map hndRem hnotnd
  exact ⟨s, t, (List.mem_filter.mp hs).1, (List.mem_filter.mp ht).1, hne,
    of_decide_eq_true (List.mem_filter.mp hs).2,
    of_decide_eq_true (List.mem_filter.mp ht).2, hfb⟩

def checkRefutableTwo (codes S : List (Code p c)) : Bool :=
  checkRefutableTwoM codes (S.map mkMCode)

theorem checkRefutableTwo_sound {S : List (Code p c)} (hnd : S.Nodup)
    (hok : checkRefutableTwo (fastAllCodes p c) S = true) :
    Refutable (fun s => s ∈ S) 2 := by
  have hmap : (S.map mkMCode).map MCode.code = S := by
    simp [mkMCode, List.map_map, Function.comp_def]
  have href := checkRefutableTwoM_sound (hmap.symm ▸ hnd) hok
  rwa [hmap] at href

/-! ## Section 6: General `k = 4` Refutation Certificate Parser and Sound Checker -/

inductive G3Reason where
  | capS
  | nonSplitN
  | exhaustiveD
deriving DecidableEq, Repr

structure G3Line (p c : Nat) where
  g3 : Code p c
  r3 : Feedback
  reason : G3Reason

structure G2Block (p c : Nat) where
  g2 : Code p c
  r2 : Feedback
  lines : List (G3Line p c)

private def findAfterToken (key : List Char) : List (List Char) → Option (List Char)
  | [] => none
  | [_] => none
  | a :: b :: rest => if a == key then some b else findAfterToken key (b :: rest)

private def parseG3Reason : List Char → Option G3Reason
  | ['S'] => some .capS
  | ['N'] => some .nonSplitN
  | ['D'] => some .exhaustiveD
  | _ => none

def parseK4Cert (p c : Nat) (data : String) : Option (List (G2Block p c)) :=
  let lines := certificateCharLines data
  let rec go : List (List (List Char)) → Option (Code p c × Feedback × List (G3Line p c)) →
      List (G2Block p c) → Option (List (G2Block p c))
    | [], none, acc => some acc.reverse
    | [], some _, _ => none
    | tokens :: rest, cur, acc =>
      match tokens with
      | ['G', '2'] :: g2Tok :: tail =>
        match cur with
        | some _ => none
        | none => do
          let g2 ← parseCodeChars p c g2Tok
          let r2Tok ← findAfterToken ['B', 'U', 'C', 'K', 'E', 'T'] tail
          let r2 ← parseReplyChars r2Tok
          go rest (some (g2, r2, [])) acc
      | ['E', 'N', 'D'] :: g2Tok :: r2Tok :: statusTok :: _ =>
        match cur with
        | none => none
        | some (g2, r2, g3s) => do
          let g2' ← parseCodeChars p c g2Tok
          let r2' ← parseReplyChars r2Tok
          if g2 == g2' && r2 == r2' then
            let acc' :=
              if statusTok == ['R', 'E', 'F', 'U', 'T', 'E', 'D'] then
                { g2 := g2, r2 := r2, lines := g3s.reverse } :: acc
              else acc
            go rest none acc'
          else none
      | [g3Tok, r3Tok, reasonTok] =>
        match cur with
        | none => none
        | some (g2, r2, g3s) => do
          let g3 ← parseCodeChars p c g3Tok
          let r3 ← parseReplyChars r3Tok
          let reason ← parseG3Reason reasonTok
          go rest (some (g2, r2, { g3 := g3, r3 := r3, reason := reason } :: g3s)) acc
      | _ => none
  go lines none []

def isNonSplittingBool (S : List (Code p c)) (g : Code p c) (r : Feedback) : Bool :=
  S.all (fun s => decide (g ≠ s ∧ feedback g s = r))

theorem isNonSplittingBool_sound {S : List (Code p c)} {g : Code p c} {r : Feedback}
    (hok : isNonSplittingBool S g r = true) : NonSplitting (fun s => s ∈ S) g :=
  ⟨r, fun s hs => of_decide_eq_true (List.all_eq_true.mp hok s hs)⟩

theorem isNonSplittingMBool_sound {S : List (MCode p c)} {g : Code p c} {r : Feedback}
    (hok : isNonSplittingMBool S g r = true) : NonSplitting (fun s => s ∈ S.map MCode.code) g := by
  rw [isNonSplittingMBool_eq] at hok
  exact isNonSplittingBool_sound hok

def isNonSplittingAnyM (S : List (MCode p c)) (g : Code p c) : Bool :=
  match S with
  | [] => false
  | s :: _ => isNonSplittingMBool S g (mfeedback g s)

theorem isNonSplittingAnyM_sound {S : List (MCode p c)} {g : Code p c}
    (hok : isNonSplittingAnyM S g = true) : NonSplitting (fun s => s ∈ S.map MCode.code) g := by
  cases S with
  | nil => simp [isNonSplittingAnyM] at hok
  | cons s _ => exact isNonSplittingMBool_sound hok

def isNonSplittingAny (S : List (Code p c)) (g : Code p c) : Bool :=
  match S with
  | [] => false
  | s :: _ => isNonSplittingBool S g (feedback g s)

theorem isNonSplittingAny_sound {S : List (Code p c)} {g : Code p c}
    (hok : isNonSplittingAny S g = true) : NonSplitting (fun s => s ∈ S) g := by
  cases S with
  | nil => simp [isNonSplittingAny] at hok
  | cons s _ => exact isNonSplittingBool_sound hok

def checkG3LineM (codes : List (Code p c))
    (cap2Lookup : Feedback → Nat) (B2 : List (MCode p c)) (line : G3Line p c) : Bool :=
  match line.reason with
  | .capS =>
    fastCountBranchGt (cap2Lookup line.r3) B2 line.g3 line.r3
  | .nonSplitN =>
    isNonSplittingMBool B2 line.g3 line.r3
  | .exhaustiveD =>
    let B3 := filterMBranch B2 line.g3 line.r3
    checkRefutableTwoM codes B3

def checkG2BlockM (codes : List (Code p c))
    (g1Syms : List (Symmetry p c)) (cap2Lookup : Feedback → Nat)
    (B1 : List (MCode p c)) (blk : G2Block p c) : Bool :=
  let B2 := filterMBranch B1 blk.g2 blk.r2
  if B2.isEmpty then false
  else
    let stab := g1Syms.filter (fun τ => decide (τ.act blk.g2 = blk.g2))
    coversOrbit codes stab (blk.lines.map G3Line.g3) &&
    blk.lines.all (checkG3LineM codes cap2Lookup B2)

def lookupOrCompute (tbl : List (Feedback × Nat)) (f : Feedback → Nat) (r : Feedback) : Nat :=
  match tbl.find? (fun entry => entry.1 == r) with
  | some (_, v) => v
  | none => f r

theorem lookupOrCompute_eq {tbl : List (Feedback × Nat)} {f : Feedback → Nat}
    (htbl : ∀ entry ∈ tbl, entry.2 = f entry.1) (r : Feedback) :
    lookupOrCompute tbl f r = f r := by
  unfold lookupOrCompute
  cases hf : tbl.find? (fun entry => entry.1 == r) with
  | none => rfl
  | some entry =>
    have hmem := List.mem_of_find?_eq_some hf
    have heq : entry.1 = r := by simpa using List.find?_some hf
    simpa [heq] using htbl entry hmem

def bestBucketReplyM {p c : Nat} (B1 : List (MCode p c)) (rep : Code p c) : Option Feedback :=
  let tagged := B1.filterMap (fun s =>
    if rep == s.code then none else some (mfeedback rep s))
  let qs := fastNonWinReplies B1 rep
  let pick := qs.foldl (fun (best : Option (Feedback × Nat)) (q : Feedback) =>
    let sz : Nat := tagged.countP (fun fb => fb == q)
    match best with
    | none => some (q, sz)
    | some (_, bsz) => if bsz < sz then some (q, sz) else best) none
  pick.map Prod.fst

def checkBlockOrbitWitness {p c : Nat} (blkWitness : Array (Option (Nat × Nat)))
    (g1SymsArr : Array (Symmetry p c)) (blocksArr : Array (G2Block p c)) (rep : Code p c) : Bool :=
  match blkWitness[codeKey rep]? with
  | some (some (bi, si)) =>
    match blocksArr[bi]?, g1SymsArr[si]? with
    | some blk, some τ => decide (τ.act blk.g2 = rep)
    | _, _ => false
  | _ => false

theorem checkBlockOrbitWitness_sound {p c : Nat} {blkWitness : Array (Option (Nat × Nat))}
    {g1Syms : List (Symmetry p c)} {blocks : List (G2Block p c)} {rep : Code p c}
    (hok : checkBlockOrbitWitness blkWitness g1Syms.toArray blocks.toArray rep = true) :
    ∃ blk ∈ blocks, ∃ τ ∈ g1Syms, τ.act blk.g2 = rep := by
  unfold checkBlockOrbitWitness at hok
  split at hok
  · rename_i bi si _
    split at hok
    · rename_i blk τ hblk hτ
      exact ⟨blk, List.mem_toArray.mp (Array.mem_of_getElem? hblk),
        τ, List.mem_toArray.mp (Array.mem_of_getElem? hτ), of_decide_eq_true hok⟩
    · contradiction
  · contradiction

/-- Check a `k = 4` refutation certificate for `C(firstCode h, r1)` in `AB(p, c)`.
Recomputes all candidate buckets, stabilizer orbits, `m2`, and `m3` capacities from scratch. -/
def checkK4Refutation {p c : Nat} (h : p ≤ c) (r1 : Feedback) (data : String) : Bool :=
  match parseK4Cert p c data with
  | none => false
  | some blocks =>
    let codes := fastAllCodes p c
    let mcodes := fastAllMCodes p c
    let g1 := firstCode h
    let B1M := filterMBranch mcodes g1 r1
    if B1M.isEmpty then false
    else
      let g1Syms := g1Symmetries h
      let g1Reps := orbitReps codes g1Syms
      if !coversOrbit codes g1Syms g1Reps then false
      else
        let cap2Keys := fastNonWinReplies mcodes g1
        let cap2Tbl := cap2Keys.map fun r => (r, cap2WithMCodes h mcodes g1Reps r)
        let cap2Lookup := lookupOrCompute cap2Tbl (cap2WithMCodes h mcodes g1Reps)
        if !blocks.all (checkG2BlockM codes g1Syms cap2Lookup B1M) then false
        else
          let g1SymsArr := g1Syms.toArray
          let blocksArr := blocks.toArray
          let blkWitness := buildOrbitWitness g1SymsArr (blocks.map G2Block.g2).toArray
          let isRepCoveredByNSOrBlock (rep : Code p c) : Bool :=
            isNonSplittingAnyM B1M rep ||
            checkBlockOrbitWitness blkWitness g1SymsArr blocksArr rep
          let uncovered := g1Reps.filter (fun rep => !isRepCoveredByNSOrBlock rep)
          let repStabs := mkRepStabs codes g1Syms g1Reps
          let cap3Fn := cap3WithRepStabs h mcodes cap2Lookup repStabs
          let cap3Keys := dedup (uncovered.filterMap (bestBucketReplyM B1M))
          let cap3Tbl := cap3Keys.map fun r => (r, cap3Fn r)
          let cap3Lookup := lookupOrCompute cap3Tbl cap3Fn
          uncovered.all fun rep =>
            let hintOk := match bestBucketReplyM B1M rep with
              | some r2 => fastCountBranchGt (cap3Lookup r2) B1M rep r2
              | none => false
            hintOk || (fastNonWinReplies B1M rep).any fun r2 =>
              fastCountBranchGt (cap3Lookup r2) B1M rep r2

theorem checkK4Refutation_sound {p c : Nat} (h : p ≤ c) (r1 : Feedback) (data : String)
    (ok : checkK4Refutation h r1 data = true) : Lower p c 5 := by
  unfold checkK4Refutation at ok
  cases hparse : parseK4Cert p c data with
  | none => simp [hparse] at ok
  | some blocks =>
    simp only [hparse] at ok
    let codes := fastAllCodes p c
    let mcodes := fastAllMCodes p c
    let g1 := firstCode h
    let B1M := filterMBranch mcodes g1 r1
    let B1 := filterBranch codes g1 r1
    have hmcodes : mcodes.map MCode.code = codes := map_code_fastAllMCodes p c
    have hB1map : B1M.map MCode.code = B1 := by
      simp only [B1M, B1, filterMBranch_map_code, hmcodes]
    let g1Syms := g1Symmetries h
    let g1Reps := orbitReps codes g1Syms
    let cap2Keys := fastNonWinReplies mcodes g1
    let cap2Tbl := cap2Keys.map fun r => (r, cap2WithMCodes h mcodes g1Reps r)
    let cap2Lookup := lookupOrCompute cap2Tbl (cap2WithMCodes h mcodes g1Reps)
    have hB1ne : B1M.isEmpty = false := by
      cases hne : B1M.isEmpty
      · rfl
      · change (if B1M.isEmpty then false else _) = true at ok
        simp [hne] at ok
    change (if B1M.isEmpty then false else
      if !coversOrbit codes g1Syms g1Reps then false else
      if !blocks.all (checkG2BlockM codes g1Syms cap2Lookup B1M) then false else _) = true at ok
    simp only [hB1ne, Bool.false_eq_true, ↓reduceIte] at ok
    have hG1cov : coversOrbit codes g1Syms g1Reps = true := by
      cases hc : coversOrbit codes g1Syms g1Reps
      · simp [hc] at ok
      · rfl
    simp only [hG1cov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    have hcap2Eq : ∀ r, cap2Lookup r = cap2WithReps h g1Reps r := fun r => by
      have h1 : cap2Lookup r = cap2WithMCodes h mcodes g1Reps r :=
        lookupOrCompute_eq (fun entry hm => by
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; rfl) r
      exact h1
    have hblocksOk : blocks.all (checkG2BlockM codes g1Syms cap2Lookup B1M) = true := by
      cases hb : blocks.all (checkG2BlockM codes g1Syms cap2Lookup B1M)
      · simp [hb] at ok
      · rfl
    simp only [hblocksOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    have hG1fix : ∀ τ ∈ g1Syms, τ.act g1 = g1 := fun τ hτ => g1Symmetries_fixes_firstCode h hτ
    have hB1nd : B1.Nodup := nodup_filterBranch (nodup_fastAllCodes p c) g1 r1
    have hB1ex : ∃ s, s ∈ B1 := by
      cases hB1M : B1M with
      | nil => simp [hB1M] at hB1ne
      | cons sm _ =>
        exact ⟨sm.code, by rw [← hB1map, hB1M]; simp⟩
    -- Soundness of every verified G2 block
    have hblockSound : ∀ blk ∈ blocks, Refutable (branch (fun x => x ∈ B1) blk.g2 blk.r2) 3 := by
      intro blk hblk
      have hchk := List.all_eq_true.mp hblocksOk blk hblk
      unfold checkG2BlockM at hchk
      let B2M := filterMBranch B1M blk.g2 blk.r2
      let B2 := filterBranch B1 blk.g2 blk.r2
      have hB2map : B2M.map MCode.code = B2 := by
        simp only [B2M, B2, filterMBranch_map_code, hB1map]
      have hB2ne : B2M.isEmpty = false := by
        cases hne2 : B2M.isEmpty
        · rfl
        · change (if B2M.isEmpty then false else _) = true at hchk
          simp [hne2] at hchk
      change (if B2M.isEmpty then false else _) = true at hchk
      simp only [hB2ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      obtain ⟨hStabCov, hLinesOk⟩ := hchk
      have hB2nd : B2.Nodup := nodup_filterBranch hB1nd blk.g2 blk.r2
      have hB2ex : ∃ s, s ∈ B2 := by
        cases hB2 : B2M with
        | nil => simp [hB2] at hB2ne
        | cons sm _ => exact ⟨sm.code, by rw [← hB2map, hB2]; simp⟩
      apply (refutable_congr (mem_filterBranch B1 blk.g2 blk.r2)).mp
      apply refutable_succ_of_orbit_cover_or_nonsplit (representatives := fun g3 => g3 ∈ blk.lines.map G3Line.g3) hB2ex
      · intro g3
        obtain ⟨rep3, hrep3, τ, hτ, heq3⟩ := coversOrbit_sound hStabCov g3
        refine ⟨rep3, hrep3, τ, heq3, fun s => ?_⟩
        have hτG1 : τ ∈ g1Syms := (List.mem_filter.mp hτ).1
        have hτG2 : τ.act blk.g2 = blk.g2 := of_decide_eq_true (List.mem_filter.mp hτ).2
        simp only [Symmetry.image, B2]
        rw [mem_filterBranch, mem_filterBranch]
        have hB1inv : τ.inv s ∈ B1 ↔ s ∈ B1 := Symmetry.mem_firstBranch_iff (hG1fix τ hτG1) r1 s
        have hbr := τ.branch_image (fun x => x ∈ B1) blk.g2 blk.r2 s
        simpa only [Symmetry.image, hB1inv, hτG2, branch] using hbr
      · intro rep3 hrep3
        obtain ⟨line, hline, rfl⟩ := List.mem_map.mp hrep3
        have hlineOk := List.all_eq_true.mp hLinesOk line hline
        unfold checkG3LineM at hlineOk
        cases hrea : line.reason with
        | capS =>
          simp only [hrea] at hlineOk
          right
          refine ⟨line.r3, (refutable_congr (mem_filterBranch B2 line.g3 line.r3)).mp ?_⟩
          have hgt : cap2WithReps h g1Reps line.r3 < (filterBranch B2 line.g3 line.r3).length := by
            have h1 := fastCountBranchGt_sound hlineOk
            rwa [hB2map, hcap2Eq line.r3] at h1
          exact refutable_two_of_gt_cap2WithReps h hG1fix hG1cov
            (nodup_filterBranch hB2nd line.g3 line.r3)
            (fun s hs => by
              have hbr := (mem_filterBranch B2 line.g3 line.r3 s).mp hs
              exact ⟨trivial, hbr.2⟩)
            hgt
        | nonSplitN =>
          simp only [hrea] at hlineOk
          left
          have hns := isNonSplittingMBool_sound hlineOk
          rwa [hB2map] at hns
        | exhaustiveD =>
          simp only [hrea] at hlineOk
          right
          refine ⟨line.r3, (refutable_congr (mem_filterBranch B2 line.g3 line.r3)).mp ?_⟩
          have hB3map : (filterMBranch B2M line.g3 line.r3).map MCode.code =
              filterBranch B2 line.g3 line.r3 := by
            rw [filterMBranch_map_code, hB2map]
          have href := checkRefutableTwoM_sound (hB3map.symm ▸ nodup_filterBranch hB2nd line.g3 line.r3) hlineOk
          rwa [hB3map] at href
    -- Soundness of Refutable B1 4
    let g1SymsArr := g1Syms.toArray
    let blocksArr := blocks.toArray
    let blkWitness := buildOrbitWitness g1SymsArr (blocks.map G2Block.g2).toArray
    let isRepCovered (rep : Code p c) : Bool :=
      isNonSplittingAnyM B1M rep || checkBlockOrbitWitness blkWitness g1SymsArr blocksArr rep
    let uncovered := g1Reps.filter (fun rep => !isRepCovered rep)
    let repStabs := mkRepStabs codes g1Syms g1Reps
    let cap3Fn := cap3WithRepStabs h mcodes cap2Lookup repStabs
    let cap3Keys := dedup (uncovered.filterMap (bestBucketReplyM B1M))
    let cap3Tbl := cap3Keys.map fun r => (r, cap3Fn r)
    let cap3Lookup := lookupOrCompute cap3Tbl cap3Fn
    have hcap3Eq : ∀ r, cap3Lookup r = cap3Fn r := fun r =>
      lookupOrCompute_eq (fun entry hm => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; rfl) r
    have hB1Ref4 : Refutable (fun x => x ∈ B1) 4 := by
      apply refutable_succ_of_orbit_cover_or_nonsplit (representatives := fun rep => rep ∈ g1Reps) hB1ex
      · intro g2
        obtain ⟨rep, hrep, τ, hτ, heq⟩ := coversOrbit_sound hG1cov g2
        refine ⟨rep, hrep, τ, heq, fun s => ?_⟩
        exact Symmetry.mem_firstBranch_iff (hG1fix τ hτ) r1 s
      · intro rep hrep
        by_cases hcovRep : isRepCovered rep = true
        · cases Bool.or_eq_true_iff.mp hcovRep with
          | inl hns =>
            left
            have hns' := isNonSplittingAnyM_sound hns
            rwa [hB1map] at hns'
          | inr hblkWit =>
            right
            obtain ⟨blk, hblk, τ, hτ, heq'⟩ := checkBlockOrbitWitness_sound hblkWit
            have hrefBlk := hblockSound blk hblk
            refine ⟨blk.r2, ?_⟩
            have moved := (τ.refutable_image (branch (fun x => x ∈ B1) blk.g2 blk.r2)).mpr hrefBlk
            apply (refutable_congr (t := branch (fun x => x ∈ B1) rep blk.r2) (fun s => ?_)).mp moved
            have hB1inv : ∀ x, τ.image (fun y => y ∈ B1) x ↔ x ∈ B1 :=
              fun x => Symmetry.mem_firstBranch_iff (hG1fix τ hτ) r1 x
            simpa only [heq', branch, hB1inv] using τ.branch_image (fun y => y ∈ B1) blk.g2 blk.r2 s
        · right
          have hmemUnc : rep ∈ uncovered := by
            apply List.mem_filter.mpr
            refine ⟨hrep, ?_⟩
            cases hval : isRepCovered rep
            · rfl
            · exact False.elim (hcovRep hval)
          have huncOk :
              ((match bestBucketReplyM B1M rep with
                | some r2 => fastCountBranchGt (cap3Lookup r2) B1M rep r2
                | none => false) ||
               (fastNonWinReplies B1M rep).any fun r2 =>
                 fastCountBranchGt (cap3Lookup r2) B1M rep r2) = true :=
            List.all_eq_true.mp ok rep hmemUnc
          have hexR2 : ∃ r2, cap3Fn r2 < (filterBranch B1 rep r2).length := by
            cases Bool.or_eq_true_iff.mp huncOk with
            | inl hhint =>
              cases hbr : bestBucketReplyM B1M rep with
              | none => simp [hbr] at hhint
              | some r2 =>
                simp only [hbr] at hhint
                have hgt := fastCountBranchGt_sound hhint
                rw [hB1map, hcap3Eq r2] at hgt
                exact ⟨r2, hgt⟩
            | inr hany =>
              obtain ⟨r2, _, hr2Gt⟩ := List.any_eq_true.mp hany
              have hgt := fastCountBranchGt_sound hr2Gt
              rw [hB1map, hcap3Eq r2] at hgt
              exact ⟨r2, hgt⟩
          obtain ⟨r2, hgt3⟩ := hexR2
          refine ⟨r2, (refutable_congr (mem_filterBranch B1 rep r2)).mp ?_⟩
          exact refutable_three_of_gt_cap3WithRepStabs h hmcodes hG1fix hG1cov
            (fun q => by rw [hcap2Eq q]; exact Nat.le_refl _)
            (nodup_filterBranch hB1nd rep r2)
            (fun s hs => by
              have hbr := (mem_filterBranch B1 rep r2 s).mp hs
              exact ⟨trivial, hbr.2⟩)
            hgt3
    -- Lift from C(firstCode h, r1) to Lower p c 5 via first-guess symmetry
    apply lower_of_refutation
    apply refutable_succ_of_orbit_cover (representatives := fun g => g = g1)
    · intro g
      obtain ⟨τ, hτ⟩ := exists_sym_from_firstCode h g
      exact ⟨g1, rfl, τ, hτ, fun _ => Iff.rfl⟩
    · intro rep hrep
      subst hrep
      refine ⟨r1, ?_⟩
      apply (refutable_congr (fun s => ?_)).mp hB1Ref4
      rw [mem_filterBranch]
      simp [codes, branch, mem_fastAllCodes]

/-! ## Section 7: General `k = 5` / `M(4)` Refutation Soundness -/

/-- Global 4-step capacity `M(4)` computed from `cap3` over all non-win replies of `firstCode h`. -/
def cap4WithRepStabs {p c : Nat} (h : p ≤ c) (mcodes : List (MCode p c))
    (cap2Lookup : Feedback → Nat) (repStabs : List (RepStab p c)) : Nat :=
  let g1 := firstCode h
  1 + ((fastNonWinReplies mcodes g1).map
    (cap3WithRepStabs h mcodes cap2Lookup repStabs)).sum

def cap4WithReps (h : p ≤ c) (g1Syms : List (Symmetry p c)) (g1Reps : List (Code p c)) : Nat :=
  let codes := fastAllCodes p c
  let mcodes := fastAllMCodes p c
  let repStabs := mkRepStabs codes g1Syms g1Reps
  cap4WithRepStabs h mcodes (cap2WithMCodes h mcodes g1Reps) repStabs

theorem refutable_four_of_gt_cap4WithRepStabs (h : p ≤ c)
    {mcodes : List (MCode p c)}
    (hmcodes : mcodes.map MCode.code = fastAllCodes p c)
    {g1Syms : List (Symmetry p c)} {g1Reps : List (Code p c)}
    (hfix : ∀ τ ∈ g1Syms, τ.act (firstCode h) = firstCode h)
    (hcov : coversOrbit (fastAllCodes p c) g1Syms g1Reps = true)
    {cap2Lookup : Feedback → Nat}
    (hcap2 : ∀ q, cap2WithReps h g1Reps q ≤ cap2Lookup q)
    {S : List (Code p c)}
    (hnd : S.Nodup)
    (hgt : cap4WithRepStabs h mcodes cap2Lookup
        (mkRepStabs (fastAllCodes p c) g1Syms g1Reps) < S.length) :
    Refutable (fun s => s ∈ S) 4 := by
  intro g
  obtain ⟨σ, hσ⟩ := exists_sym_from_firstCode h g
  let g1 := firstCode h
  let repStabs := mkRepStabs (fastAllCodes p c) g1Syms g1Reps
  let cap3Fn := cap3WithRepStabs h mcodes cap2Lookup repStabs
  let S_eq := S.filter (fun s => decide (g = s))
  let S_ne := S.filter (fun s => !decide (g = s))
  have hpart : S.length = S_eq.length + S_ne.length := length_filter_partition S _
  have hwin_le : S_eq.length ≤ 1 := by
    have hsub1 : ∀ x ∈ S_eq, x ∈ [g] := by
      intro x hx
      have hxEq : g = x := of_decide_eq_true (List.mem_filter.mp hx).2
      simp [hxEq]
    simpa using nodup_length_le_of_subset (hnd.filter _) hsub1
  let qs := fastNonWinReplies mcodes g1
  have hkeys : ∀ s ∈ S_ne, feedback g s ∈ qs := by
    intro s hs
    have hne : g ≠ s := by
      have h2 := (List.mem_filter.mp hs).2
      simp at h2
      exact h2
    have hmem : σ.inv s ∈ mcodes.map MCode.code := by
      rw [hmcodes]; exact mem_fastAllCodes _
    obtain ⟨sm, hsm, hsmEq⟩ := List.mem_map.mp hmem
    have hne1 : g1 ≠ sm.code := by
      intro eq
      apply hne
      rw [← hσ]
      change σ.act g1 = s
      rw [eq, hsmEq, σ.rightInv]
    have hfb : feedback g s = feedback g1 sm.code := by
      have hpres := σ.preserves g1 (σ.inv s)
      rw [hσ, σ.rightInv] at hpres
      rw [hsmEq]
      exact hpres
    rw [hfb]
    exact mem_fastNonWinReplies_of_mem hsm hne1
  have hne_le : S_ne.length ≤ (qs.map (fun r => (filterBranch S g r).length)).sum := by
    have h1 := length_le_sum_filter_keys S_ne (feedback g) qs hkeys
    have heqLen : ∀ r, (S_ne.filter (fun s => decide (feedback g s = r))).length =
        (filterBranch S g r).length := by
      intro r
      congr 1
      simp only [S_ne, filterBranch, List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hxg : g = x <;> by_cases hfb : feedback g x = r <;> simp [hxg, hfb]
    simpa only [heqLen] using h1
  have hsum_gt : (qs.map cap3Fn).sum < (qs.map (fun r => (filterBranch S g r).length)).sum := by
    have hgt' : 1 + (qs.map cap3Fn).sum < S.length := hgt
    omega
  obtain ⟨r, _, hrGt⟩ := exists_gt_of_sum_lt hsum_gt
  refine ⟨r, (refutable_congr (mem_filterBranch S g r)).mp ?_⟩
  exact refutable_three_of_gt_cap3WithRepStabs h hmcodes hfix hcov hcap2
    (nodup_filterBranch hnd g r)
    (fun s hs => by
      have hbr := (mem_filterBranch S g r s).mp hs
      exact ⟨trivial, hbr.2⟩)
    hrGt

theorem refutable_four_of_gt_cap4WithReps (h : p ≤ c)
    {g1Syms : List (Symmetry p c)} {g1Reps : List (Code p c)}
    (hfix : ∀ τ ∈ g1Syms, τ.act (firstCode h) = firstCode h)
    (hcov : coversOrbit (fastAllCodes p c) g1Syms g1Reps = true)
    {S : List (Code p c)}
    (hnd : S.Nodup)
    (hgt : cap4WithReps h g1Syms g1Reps < S.length) :
    Refutable (fun s => s ∈ S) 4 :=
  refutable_four_of_gt_cap4WithRepStabs h (map_code_fastAllMCodes p c) hfix hcov
    (fun _ => Nat.le_refl _) hnd hgt

/-- Exhaustive 3-step refutation check for `D`-lines in `k = 5` certificates:
for every legal guess `g`, either some non-win reply exceeds `cap2` or its branch
is refutable in 2 steps. -/
def checkRefutableThreeM (codes : List (Code p c)) (cap2Lookup : Feedback → Nat)
    (S : List (MCode p c)) : Bool :=
  codes.all fun g =>
    let qs := fastNonWinReplies S g
    qs.any (fun r => fastCountBranchGt (cap2Lookup r) S g r) ||
    qs.any (fun r => checkRefutableTwoM codes (filterMBranch S g r))

theorem checkRefutableThreeM_sound (h : p ≤ c)
    {g1Syms : List (Symmetry p c)} {g1Reps : List (Code p c)}
    (hfix : ∀ τ ∈ g1Syms, τ.act (firstCode h) = firstCode h)
    (hcov : coversOrbit (fastAllCodes p c) g1Syms g1Reps = true)
    {cap2Lookup : Feedback → Nat}
    (hcap2 : ∀ q, cap2WithReps h g1Reps q ≤ cap2Lookup q)
    {S : List (MCode p c)} (hnd : (S.map MCode.code).Nodup)
    (hok : checkRefutableThreeM (fastAllCodes p c) cap2Lookup S = true) :
    Refutable (fun s => s ∈ S.map MCode.code) 3 := by
  intro g
  have hg := List.all_eq_true.mp hok g (mem_fastAllCodes g)
  cases Bool.or_eq_true_iff.mp hg with
  | inl hcap =>
    obtain ⟨r, _, hrGt⟩ := List.any_eq_true.mp hcap
    refine ⟨r, (refutable_congr (mem_filterBranch (S.map MCode.code) g r)).mp ?_⟩
    have hgt : cap2WithReps h g1Reps r < (filterBranch (S.map MCode.code) g r).length :=
      Nat.lt_of_le_of_lt (hcap2 r) (fastCountBranchGt_sound hrGt)
    exact refutable_two_of_gt_cap2WithReps h hfix hcov
      (nodup_filterBranch hnd g r)
      (fun s hs => by
        have hbr := (mem_filterBranch (S.map MCode.code) g r s).mp hs
        exact ⟨trivial, hbr.2⟩)
      hgt
  | inr hex =>
    obtain ⟨r, _, hrOk⟩ := List.any_eq_true.mp hex
    refine ⟨r, (refutable_congr (mem_filterBranch (S.map MCode.code) g r)).mp ?_⟩
    have hmap : (filterMBranch S g r).map MCode.code = filterBranch (S.map MCode.code) g r :=
      filterMBranch_map_code S g r
    have href := checkRefutableTwoM_sound (hmap.symm ▸ nodup_filterBranch hnd g r) hrOk
    rwa [hmap] at href

def checkG3LineK5M (codes : List (Code p c))
    (cap2Lookup cap3Lookup : Feedback → Nat) (B2 : List (MCode p c)) (line : G3Line p c) : Bool :=
  match line.reason with
  | .capS =>
    fastCountBranchGt (cap3Lookup line.r3) B2 line.g3 line.r3
  | .nonSplitN =>
    isNonSplittingMBool B2 line.g3 line.r3
  | .exhaustiveD =>
    let B3 := filterMBranch B2 line.g3 line.r3
    checkRefutableThreeM codes cap2Lookup B3

def checkG2BlockK5M (codes : List (Code p c))
    (g1Syms : List (Symmetry p c)) (cap2Lookup cap3Lookup : Feedback → Nat)
    (B1 : List (MCode p c)) (blk : G2Block p c) : Bool :=
  let B2 := filterMBranch B1 blk.g2 blk.r2
  if B2.isEmpty then false
  else
    let stab := g1Syms.filter (fun τ => decide (τ.act blk.g2 = blk.g2))
    coversOrbit codes stab (blk.lines.map G3Line.g3) &&
    blk.lines.all (checkG3LineK5M codes cap2Lookup cap3Lookup B2)

/-- Check a `k = 5` refutation certificate for `C(firstCode h, r1)` in `AB(p, c)`
(proving `Lower p c 6`). Recomputes all candidate buckets, stabilizer orbits,
`m2`, `m3`, and global `M(4)` capacities from scratch. -/
def checkK5Refutation {p c : Nat} (h : p ≤ c) (r1 : Feedback) (data : String) : Bool :=
  match parseK4Cert p c data with
  | none => false
  | some blocks =>
    let codes := fastAllCodes p c
    let mcodes := fastAllMCodes p c
    let g1 := firstCode h
    let B1M := filterMBranch mcodes g1 r1
    if B1M.isEmpty then false
    else
      let g1Syms := g1Symmetries h
      let g1Reps := orbitReps codes g1Syms
      if !coversOrbit codes g1Syms g1Reps then false
      else
        let cap2Keys := fastNonWinReplies mcodes g1
        let cap2Tbl := cap2Keys.map fun r => (r, cap2WithMCodes h mcodes g1Reps r)
        let cap2Lookup := lookupOrCompute cap2Tbl (cap2WithMCodes h mcodes g1Reps)
        let repStabs := mkRepStabs codes g1Syms g1Reps
        let cap3Fn := cap3WithRepStabs h mcodes cap2Lookup repStabs
        let cap3Tbl := cap2Keys.map fun r => (r, cap3Fn r)
        let cap3Lookup := lookupOrCompute cap3Tbl cap3Fn
        let cap4Val := 1 + (cap2Keys.map cap3Lookup).sum
        if !blocks.all (checkG2BlockK5M codes g1Syms cap2Lookup cap3Lookup B1M) then false
        else
          let g1SymsArr := g1Syms.toArray
          let blocksArr := blocks.toArray
          let blkWitness := buildOrbitWitness g1SymsArr (blocks.map G2Block.g2).toArray
          let isRepCoveredByNSOrBlock (rep : Code p c) : Bool :=
            isNonSplittingAnyM B1M rep ||
            checkBlockOrbitWitness blkWitness g1SymsArr blocksArr rep
          let uncovered := g1Reps.filter (fun rep => !isRepCoveredByNSOrBlock rep)
          uncovered.all fun rep =>
            let hintOk := match bestBucketReplyM B1M rep with
              | some r2 => fastCountBranchGt cap4Val B1M rep r2
              | none => false
            hintOk || (fastNonWinReplies B1M rep).any fun r2 =>
              fastCountBranchGt cap4Val B1M rep r2

theorem checkK5Refutation_sound {p c : Nat} (h : p ≤ c) (r1 : Feedback) (data : String)
    (ok : checkK5Refutation h r1 data = true) : Lower p c 6 := by
  unfold checkK5Refutation at ok
  cases hparse : parseK4Cert p c data with
  | none => simp [hparse] at ok
  | some blocks =>
    simp only [hparse] at ok
    let codes := fastAllCodes p c
    let mcodes := fastAllMCodes p c
    let g1 := firstCode h
    let B1M := filterMBranch mcodes g1 r1
    let B1 := filterBranch codes g1 r1
    have hmcodes : mcodes.map MCode.code = codes := map_code_fastAllMCodes p c
    have hB1map : B1M.map MCode.code = B1 := by
      simp only [B1M, B1, filterMBranch_map_code, hmcodes]
    let g1Syms := g1Symmetries h
    let g1Reps := orbitReps codes g1Syms
    let cap2Keys := fastNonWinReplies mcodes g1
    let cap2Tbl := cap2Keys.map fun r => (r, cap2WithMCodes h mcodes g1Reps r)
    let cap2Lookup := lookupOrCompute cap2Tbl (cap2WithMCodes h mcodes g1Reps)
    let repStabs := mkRepStabs codes g1Syms g1Reps
    let cap3Fn := cap3WithRepStabs h mcodes cap2Lookup repStabs
    let cap3Tbl := cap2Keys.map fun r => (r, cap3Fn r)
    let cap3Lookup := lookupOrCompute cap3Tbl cap3Fn
    let cap4Val := 1 + (cap2Keys.map cap3Lookup).sum
    have hB1ne : B1M.isEmpty = false := by
      cases hne : B1M.isEmpty
      · rfl
      · change (if B1M.isEmpty then false else _) = true at ok
        simp [hne] at ok
    change (if B1M.isEmpty then false else
      if !coversOrbit codes g1Syms g1Reps then false else
      if !blocks.all (checkG2BlockK5M codes g1Syms cap2Lookup cap3Lookup B1M) then false else _) = true at ok
    simp only [hB1ne, Bool.false_eq_true, ↓reduceIte] at ok
    have hG1cov : coversOrbit codes g1Syms g1Reps = true := by
      cases hc : coversOrbit codes g1Syms g1Reps
      · simp [hc] at ok
      · rfl
    simp only [hG1cov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    have hcap2Eq : ∀ r, cap2Lookup r = cap2WithReps h g1Reps r := fun r =>
      lookupOrCompute_eq (fun entry hm => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; rfl) r
    have hcap3Eq : ∀ r, cap3Lookup r = cap3Fn r := fun r =>
      lookupOrCompute_eq (fun entry hm => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; rfl) r
    have hcap4Eq : cap4Val = cap4WithRepStabs h mcodes cap2Lookup repStabs := by
      change 1 + (cap2Keys.map cap3Lookup).sum = 1 + (cap2Keys.map cap3Fn).sum
      congr 1
      congr 1
      exact List.map_congr_left (fun r _ => hcap3Eq r)
    have hblocksOk : blocks.all (checkG2BlockK5M codes g1Syms cap2Lookup cap3Lookup B1M) = true := by
      cases hb : blocks.all (checkG2BlockK5M codes g1Syms cap2Lookup cap3Lookup B1M)
      · simp [hb] at ok
      · rfl
    simp only [hblocksOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    have hG1fix : ∀ τ ∈ g1Syms, τ.act g1 = g1 := fun τ hτ => g1Symmetries_fixes_firstCode h hτ
    have hB1nd : B1.Nodup := nodup_filterBranch (nodup_fastAllCodes p c) g1 r1
    have hB1ex : ∃ s, s ∈ B1 := by
      cases hB1M : B1M with
      | nil => simp [hB1M] at hB1ne
      | cons sm _ =>
        exact ⟨sm.code, by rw [← hB1map, hB1M]; simp⟩
    -- Soundness of every verified G2 block (depth 4)
    have hblockSound : ∀ blk ∈ blocks, Refutable (branch (fun x => x ∈ B1) blk.g2 blk.r2) 4 := by
      intro blk hblk
      have hchk := List.all_eq_true.mp hblocksOk blk hblk
      unfold checkG2BlockK5M at hchk
      let B2M := filterMBranch B1M blk.g2 blk.r2
      let B2 := filterBranch B1 blk.g2 blk.r2
      have hB2map : B2M.map MCode.code = B2 := by
        simp only [B2M, B2, filterMBranch_map_code, hB1map]
      have hB2ne : B2M.isEmpty = false := by
        cases hne2 : B2M.isEmpty
        · rfl
        · change (if B2M.isEmpty then false else _) = true at hchk
          simp [hne2] at hchk
      change (if B2M.isEmpty then false else _) = true at hchk
      simp only [hB2ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      obtain ⟨hStabCov, hLinesOk⟩ := hchk
      have hB2nd : B2.Nodup := nodup_filterBranch hB1nd blk.g2 blk.r2
      have hB2ex : ∃ s, s ∈ B2 := by
        cases hB2 : B2M with
        | nil => simp [hB2] at hB2ne
        | cons sm _ => exact ⟨sm.code, by rw [← hB2map, hB2]; simp⟩
      apply (refutable_congr (mem_filterBranch B1 blk.g2 blk.r2)).mp
      apply refutable_succ_of_orbit_cover_or_nonsplit (representatives := fun g3 => g3 ∈ blk.lines.map G3Line.g3) hB2ex
      · intro g3
        obtain ⟨rep3, hrep3, τ, hτ, heq3⟩ := coversOrbit_sound hStabCov g3
        refine ⟨rep3, hrep3, τ, heq3, fun s => ?_⟩
        have hτG1 : τ ∈ g1Syms := (List.mem_filter.mp hτ).1
        have hτG2 : τ.act blk.g2 = blk.g2 := of_decide_eq_true (List.mem_filter.mp hτ).2
        simp only [Symmetry.image, B2]
        rw [mem_filterBranch, mem_filterBranch]
        have hB1inv : τ.inv s ∈ B1 ↔ s ∈ B1 := Symmetry.mem_firstBranch_iff (hG1fix τ hτG1) r1 s
        have hbr := τ.branch_image (fun x => x ∈ B1) blk.g2 blk.r2 s
        simpa only [Symmetry.image, hB1inv, hτG2, branch] using hbr
      · intro rep3 hrep3
        obtain ⟨line, hline, rfl⟩ := List.mem_map.mp hrep3
        have hlineOk := List.all_eq_true.mp hLinesOk line hline
        unfold checkG3LineK5M at hlineOk
        cases hrea : line.reason with
        | capS =>
          simp only [hrea] at hlineOk
          right
          refine ⟨line.r3, (refutable_congr (mem_filterBranch B2 line.g3 line.r3)).mp ?_⟩
          have hgt : cap3Fn line.r3 < (filterBranch B2 line.g3 line.r3).length := by
            have h1 := fastCountBranchGt_sound hlineOk
            rwa [hB2map, hcap3Eq line.r3] at h1
          exact refutable_three_of_gt_cap3WithRepStabs h hmcodes hG1fix hG1cov
            (fun q => by rw [hcap2Eq q]; exact Nat.le_refl _)
            (nodup_filterBranch hB2nd line.g3 line.r3)
            (fun s hs => by
              have hbr := (mem_filterBranch B2 line.g3 line.r3 s).mp hs
              exact ⟨trivial, hbr.2⟩)
            hgt
        | nonSplitN =>
          simp only [hrea] at hlineOk
          left
          have hns := isNonSplittingMBool_sound hlineOk
          rwa [hB2map] at hns
        | exhaustiveD =>
          simp only [hrea] at hlineOk
          right
          refine ⟨line.r3, (refutable_congr (mem_filterBranch B2 line.g3 line.r3)).mp ?_⟩
          have hB3map : (filterMBranch B2M line.g3 line.r3).map MCode.code =
              filterBranch B2 line.g3 line.r3 := by
            rw [filterMBranch_map_code, hB2map]
          have href := checkRefutableThreeM_sound h hG1fix hG1cov
            (fun q => by rw [hcap2Eq q]; exact Nat.le_refl _)
            (hB3map.symm ▸ nodup_filterBranch hB2nd line.g3 line.r3) hlineOk
          rwa [hB3map] at href
    -- Soundness of Refutable B1 5
    let g1SymsArr := g1Syms.toArray
    let blocksArr := blocks.toArray
    let blkWitness := buildOrbitWitness g1SymsArr (blocks.map G2Block.g2).toArray
    let isRepCovered (rep : Code p c) : Bool :=
      isNonSplittingAnyM B1M rep || checkBlockOrbitWitness blkWitness g1SymsArr blocksArr rep
    let uncovered := g1Reps.filter (fun rep => !isRepCovered rep)
    have hB1Ref5 : Refutable (fun x => x ∈ B1) 5 := by
      apply refutable_succ_of_orbit_cover_or_nonsplit (representatives := fun rep => rep ∈ g1Reps) hB1ex
      · intro g2
        obtain ⟨rep, hrep, τ, hτ, heq⟩ := coversOrbit_sound hG1cov g2
        refine ⟨rep, hrep, τ, heq, fun s => ?_⟩
        exact Symmetry.mem_firstBranch_iff (hG1fix τ hτ) r1 s
      · intro rep hrep
        by_cases hcovRep : isRepCovered rep = true
        · cases Bool.or_eq_true_iff.mp hcovRep with
          | inl hns =>
            left
            have hns' := isNonSplittingAnyM_sound hns
            rwa [hB1map] at hns'
          | inr hblkWit =>
            right
            obtain ⟨blk, hblk, τ, hτ, heq'⟩ := checkBlockOrbitWitness_sound hblkWit
            have hrefBlk := hblockSound blk hblk
            refine ⟨blk.r2, ?_⟩
            have moved := (τ.refutable_image (branch (fun x => x ∈ B1) blk.g2 blk.r2)).mpr hrefBlk
            apply (refutable_congr (t := branch (fun x => x ∈ B1) rep blk.r2) (fun s => ?_)).mp moved
            have hB1inv : ∀ x, τ.image (fun y => y ∈ B1) x ↔ x ∈ B1 :=
              fun x => Symmetry.mem_firstBranch_iff (hG1fix τ hτ) r1 x
            simpa only [heq', branch, hB1inv] using τ.branch_image (fun y => y ∈ B1) blk.g2 blk.r2 s
        · right
          have hmemUnc : rep ∈ uncovered := by
            apply List.mem_filter.mpr
            refine ⟨hrep, ?_⟩
            cases hval : isRepCovered rep
            · rfl
            · exact False.elim (hcovRep hval)
          have huncOk :
              ((match bestBucketReplyM B1M rep with
                | some r2 => fastCountBranchGt cap4Val B1M rep r2
                | none => false) ||
               (fastNonWinReplies B1M rep).any fun r2 =>
                 fastCountBranchGt cap4Val B1M rep r2) = true :=
            List.all_eq_true.mp ok rep hmemUnc
          have hexR2 : ∃ r2, cap4WithRepStabs h mcodes cap2Lookup repStabs < (filterBranch B1 rep r2).length := by
            cases Bool.or_eq_true_iff.mp huncOk with
            | inl hhint =>
              cases hbr : bestBucketReplyM B1M rep with
              | none => simp [hbr] at hhint
              | some r2 =>
                simp only [hbr] at hhint
                have hgt := fastCountBranchGt_sound hhint
                rw [hB1map, hcap4Eq] at hgt
                exact ⟨r2, hgt⟩
            | inr hany =>
              obtain ⟨r2, _, hr2Gt⟩ := List.any_eq_true.mp hany
              have hgt := fastCountBranchGt_sound hr2Gt
              rw [hB1map, hcap4Eq] at hgt
              exact ⟨r2, hgt⟩
          obtain ⟨r2, hgt4⟩ := hexR2
          refine ⟨r2, (refutable_congr (mem_filterBranch B1 rep r2)).mp ?_⟩
          exact refutable_four_of_gt_cap4WithRepStabs h hmcodes hG1fix hG1cov
            (fun q => by rw [hcap2Eq q]; exact Nat.le_refl _)
            (nodup_filterBranch hB1nd rep r2)
            hgt4
    -- Lift from C(firstCode h, r1) to Lower p c 6 via first-guess symmetry
    apply lower_of_refutation
    apply refutable_succ_of_orbit_cover (representatives := fun g => g = g1)
    · intro g
      obtain ⟨τ, hτ⟩ := exists_sym_from_firstCode h g
      exact ⟨g1, rfl, τ, hτ, fun _ => Iff.rfl⟩
    · intro rep hrep
      subst hrep
      refine ⟨r1, ?_⟩
      apply (refutable_congr (fun s => ?_)).mp hB1Ref5
      rw [mem_filterBranch]
      simp [codes, branch, mem_fastAllCodes]

end ABGame
