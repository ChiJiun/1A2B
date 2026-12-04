/-
  ABVerify/Certificate.lean
  =========================
  Master bridge theorem connecting untrusted finite certificates `(RawUpperCert, RawLowerCert)`
  to the formal specification `AB p c = k`.
-/

import ABVerify.UpperChecker
import ABVerify.LowerChecker

namespace ABVerify

/-- Combined exactness certificate for `AB(p, c) = k`. -/
structure ExactABCert where
  k : Nat
  upper : RawUpperCert
  lower : RawLowerCert
  deriving Repr

/-- Single boolean predicate verifying `AB p c = cert.k`. -/
def checkExactAB (p c : Nat) (cert : ExactABCert) : Bool :=
  decide (1 ≤ cert.k) &&
  checkUpper p c cert.k cert.upper &&
  checkLower p c (cert.k - 1) cert.lower

/-- **Master Certificate Soundness Theorem**:
    Even if the external searcher has arbitrary bugs, heuristic flaws, or broken pruning,
    if its output certificate passes `checkUpper` and `checkLower`, then:
    1. Upper bound: `∃ strategy, ∀ secret, solvesWithin strategy secret k`
    2. Lower bound: `∀ strategy, ∃ secret, ¬ solvesWithin strategy secret (k - 1)`
    3. Exact value: `AB p c = k`. -/
theorem verify_ab_exact {p c k : Nat} (hk : 1 ≤ k)
    (uCert : RawUpperCert) (lCert : RawLowerCert)
    (hu : checkUpper p c k uCert = true)
    (hl : checkLower p c (k - 1) lCert = true) :
    AB p c = k :=
  ab_eq_of_bounds hk (checkUpper_sound uCert hu) (checkLower_sound lCert hl)

theorem checkExactAB_sound {p c : Nat} (cert : ExactABCert)
    (hok : checkExactAB p c cert = true) :
    AB p c = cert.k := by
  simp only [checkExactAB, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact verify_ab_exact hok.1.1 cert.upper cert.lower hok.1.2 hok.2

end ABVerify
