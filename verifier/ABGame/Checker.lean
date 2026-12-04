import ABGame.Spec

namespace ABGame

structure Machine (p c : Nat) where
  guess : Nat → Option (Code p c)
  next : Nat → Feedback → Option Nat

def Machine.state (m : Machine p c) (root : Nat) (history : History p c) : Option Nat :=
  history.foldl (fun node entry => node.bind (fun n => m.next n entry.2)) (some root)

def Machine.strategy (m : Machine p c) (root : Nat) (fallback : Code p c) : Strategy p c :=
  fun history => ((m.state root history).bind m.guess).getD fallback

def Machine.replay (m : Machine p c) (secret : Code p c) (node : Option Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    match node with
    | none => false
    | some n =>
      match m.guess n with
      | none => false
      | some g => if g = secret then true
        else m.replay secret (m.next n (feedback g secret)) k

theorem Machine.replay_sound (m : Machine p c) (root : Nat) (history : History p c)
    (secret : Code p c) (fallback : Code p c) (k : Nat)
    (ok : m.replay secret (m.state root history) k = true) :
    solvesFrom (m.strategy root fallback) history secret k := by
  induction k generalizing history with
  | zero => simp [Machine.replay] at ok
  | succ k ih =>
    cases hnode : m.state root history with
    | none => simp [Machine.replay, hnode] at ok
    | some node =>
      cases hguess : m.guess node with
      | none => simp [Machine.replay, hnode, hguess] at ok
      | some g =>
        have hg : m.strategy root fallback history = g := by
          simp [Machine.strategy, hnode, hguess]
        by_cases same : g = secret
        · simp [solvesFrom, hg, same]
        · simp only [solvesFrom, hg, if_neg same]
          apply ih
          have hnext : m.state root (history ++ [(g, feedback g secret)]) =
              m.next node (feedback g secret) := by
            simpa [Machine.state, List.foldl_append] using
              congrArg (fun n => n.bind (fun i => m.next i (feedback g secret))) hnode
          simpa [Machine.replay, hnode, hguess, hnext, same] using ok

def Machine.check (m : Machine p c) (root depth : Nat) : Bool :=
  (allCodes p c).all (fun s => m.replay s (some root) depth)

theorem Machine.check_sound (m : Machine p c) (root depth : Nat) (fallback : Code p c)
    (ok : m.check root depth = true) : Upper p c depth := by
  refine ⟨m.strategy root fallback, fun secret => ?_⟩
  apply m.replay_sound root [] secret fallback depth
  exact List.all_eq_true.mp ok secret (mem_allCodes secret)

abbrev State (p c : Nat) := Code p c → Prop

/-- Only non-winning histories are relevant for a refutation. -/
def branch (state : State p c) (g : Code p c) (reply : Feedback) : State p c :=
  fun s => state s ∧ g ≠ s ∧ feedback g s = reply

def Refutable (state : State p c) : Nat → Prop
  | 0 => ∃ s, state s
  | k + 1 => ∀ g : Code p c, ∃ reply, Refutable (branch state g reply) k

theorem Refutable.sound {state : State p c} (refuted : Refutable state k)
    (strategy : Strategy p c) (history : History p c) :
    ∃ s, state s ∧ ¬ solvesFrom strategy history s k := by
  induction k generalizing state history with
  | zero =>
    obtain ⟨s, hs⟩ := refuted
    exact ⟨s, hs, by simp [solvesFrom]⟩
  | succ k ih =>
    obtain ⟨reply, failing⟩ := refuted (strategy history)
    obtain ⟨s, ⟨hs, different, actual⟩, cannot⟩ :=
      ih failing (history ++ [(strategy history, reply)])
    exact ⟨s, hs, by simpa [solvesFrom, different, actual] using cannot⟩

theorem lower_of_refutation (refuted : Refutable (fun _ : Code p c => True) k) :
    Lower p c k := by
  intro strategy
  obtain ⟨s, _, fails⟩ := refuted.sound strategy []
  exact ⟨s, fails⟩

theorem refutable_congr {s t : State p c} (same : ∀ x, s x ↔ t x) :
    Refutable s k ↔ Refutable t k := by
  induction k generalizing s t with
  | zero => exact exists_congr same
  | succ k ih =>
    change (∀ g, ∃ r, Refutable (branch s g r) k) ↔
      (∀ g, ∃ r, Refutable (branch t g r) k)
    exact forall_congr' (fun g => exists_congr fun r =>
      ih (fun x => by simp only [branch, same x]))

structure Symmetry (p c : Nat) where
  act : Code p c → Code p c
  inv : Code p c → Code p c
  leftInv : ∀ x, inv (act x) = x
  rightInv : ∀ x, act (inv x) = x
  preserves : ∀ g s, feedback (act g) (act s) = feedback g s

def Symmetry.image (τ : Symmetry p c) (state : State p c) : State p c :=
  fun s => state (τ.inv s)

theorem Symmetry.branch_image (τ : Symmetry p c) (state : State p c)
    (g : Code p c) (r : Feedback) (s : Code p c) :
    τ.image (branch state g r) s ↔ branch (τ.image state) (τ.act g) r s := by
  have heq : g = τ.inv s ↔ τ.act g = s := by
    constructor
    · intro h
      rw [h, τ.rightInv]
    · intro h
      rw [← h, τ.leftInv]
  have hfb : feedback (τ.act g) s = feedback g (τ.inv s) := by
    simpa only [τ.rightInv] using τ.preserves g (τ.inv s)
  have hne : g ≠ τ.inv s ↔ τ.act g ≠ s := by
    constructor
    · intro h h'
      exact h (heq.mpr h')
    · intro h h'
      exact h (heq.mp h')
  simp only [Symmetry.image, branch, hne, hfb]

theorem Symmetry.refutable_image (τ : Symmetry p c) (state : State p c) :
    Refutable (τ.image state) k ↔ Refutable state k := by
  induction k generalizing state with
  | zero =>
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨τ.inv s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨τ.act s, by simpa [Symmetry.image, τ.leftInv] using hs⟩
  | succ k ih =>
    constructor
    · intro h g
      obtain ⟨r, hr⟩ := h (τ.act g)
      exact ⟨r, (ih _).mp ((refutable_congr (τ.branch_image state g r)).mpr hr)⟩
    · intro h g
      obtain ⟨r, hr⟩ := h (τ.inv g)
      have transfer := (refutable_congr (τ.branch_image state (τ.inv g) r)).mp ((ih _).mpr hr)
      exact ⟨r, by simpa only [τ.rightInv] using transfer⟩

/-- A table supplies a failing reply and child for every legal guess. The checker
recomputes the surviving candidates from the current state. -/
abbrev RefutationTable (p c : Nat) := Nat → Code p c → Option (Feedback × Nat)

def filterBranch (state : List (Code p c)) (guess : Code p c) (r : Feedback) :=
  state.filter (fun s => decide (guess ≠ s ∧ feedback guess s = r))

theorem mem_filterBranch (state : List (Code p c)) (guess : Code p c) (r : Feedback)
    (s : Code p c) :
    s ∈ filterBranch state guess r ↔ branch (fun x => x ∈ state) guess r s := by
  simp [filterBranch, branch]

def checkRefutation (table : RefutationTable p c) (state : List (Code p c))
    (node : Nat) : Nat → Bool
  | 0 => !state.isEmpty
  | k + 1 => (allCodes p c).all fun guess =>
    match table node guess with
    | none => false
    | some (reply, child) => checkRefutation table (filterBranch state guess reply) child k

theorem checkRefutation_sound (table : RefutationTable p c) (state : List (Code p c))
    (node depth : Nat) (ok : checkRefutation table state node depth = true) :
    Refutable (fun s => s ∈ state) depth := by
  induction depth generalizing state node with
  | zero =>
    cases state with
    | nil => simp [checkRefutation] at ok
    | cons s rest => exact ⟨s, by simp⟩
  | succ depth ih =>
    intro guess
    have h := List.all_eq_true.mp ok guess (mem_allCodes guess)
    cases entered : table node guess with
    | none => simp [entered] at h
    | some step =>
      obtain ⟨reply, child⟩ := step
      refine ⟨reply, (refutable_congr (mem_filterBranch state guess reply)).mp ?_⟩
      exact ih _ child (by simpa [entered] using h)

theorem Refutable.mono {s t : State p c}
    (subset : ∀ x, s x → t x) (h : Refutable s k) : Refutable t k := by
  induction k generalizing s t with
  | zero =>
    obtain ⟨x, hx⟩ := h
    exact ⟨x, subset x hx⟩
  | succ k ih =>
    intro guess
    obtain ⟨r, hr⟩ := h guess
    exact ⟨r, ih (fun x hx => ⟨subset x hx.1, hx.2⟩) hr⟩

/-- A same-reply pair which survives the guess needs more than one further guess. -/
theorem refutable_two_of_collisions {state : State p c}
    (collision : ∀ g : Code p c, ∃ s t, state s ∧ state t ∧
      s ≠ t ∧ g ≠ s ∧ g ≠ t ∧ feedback g s = feedback g t) :
    Refutable state 2 := by
  intro g
  obtain ⟨s, t, hs, ht, different, hgs, hgt, reply⟩ := collision g
  refine ⟨feedback g s, fun next => ?_⟩
  by_cases hit : next = s
  · exact ⟨feedback next t, t, ⟨ht, hgt, reply.symm⟩, by rwa [hit], rfl⟩
  · exact ⟨feedback next s, s, ⟨hs, hgs, rfl⟩, hit, rfl⟩

def compatible : History p c → State p c
  | [] => fun _ => True
  | (g, reply) :: history => branch (compatible history) g reply

theorem Symmetry.compatible_fixed (τ : Symmetry p c) (history : History p c)
    (fixed : ∀ entry ∈ history, τ.act entry.1 = entry.1) (secret : Code p c) :
    τ.image (compatible history) secret ↔ compatible history secret := by
  induction history with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨guess, reply⟩ := entry
    have same := fixed (guess, reply) (by simp)
    have hrest := ih (fun e he => fixed e (by simp [he]))
    change τ.image (branch (compatible rest) guess reply) secret ↔
      branch (compatible rest) guess reply secret
    rw [τ.branch_image, same]
    simp only [branch, hrest]

/-- Checked orbit coverage suffices if each symmetry preserves the current state. -/
theorem refutable_succ_of_orbit_cover {state representatives : State p c}
    (coverage : ∀ g, ∃ rep, representatives rep ∧ ∃ τ : Symmetry p c,
      τ.act rep = g ∧ ∀ s, τ.image state s ↔ state s)
    (witness : ∀ rep, representatives rep → ∃ r, Refutable (branch state rep r) k) :
    Refutable state (k + 1) := by
  intro g
  obtain ⟨rep, hrep, τ, eq, invariant⟩ := coverage g
  obtain ⟨r, hr⟩ := witness rep hrep
  refine ⟨r, ?_⟩
  have moved := (τ.refutable_image (branch state rep r)).mpr hr
  apply (refutable_congr (t := branch state g r) (fun s => ?_)).mp moved
  simpa only [eq, branch, invariant] using τ.branch_image state rep r s

end ABGame
