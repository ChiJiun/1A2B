/-
  ABVerify/Benchmark59.lean
  =========================
  Staging harness for `AB(5, 9)` (and `AB(5, 5) ... AB(5, 10)`).

  Once the untrusted main searcher emits its upper- and lower-bound certificates,
  `cert_to_lean.py` emits `ABVerify/Generated/Cert59.lean` defining:
    - `k59 : Nat`
    - `upperCert59 : RawUpperCert`
    - `lowerCert59 : RawLowerCert`
  which plug directly into:
    - `theorem ab_5_9_upper : ∃ strategy, ∀ secret, solvesWithin strategy secret k59`
    - `theorem ab_5_9_lower : ∀ strategy, ∃ secret, ¬ solvesWithin strategy secret (k59 - 1)`
    - `theorem ab_exact : AB 5 9 = k59`
-/

import ABVerify.Certificate

namespace ABVerify.Benchmark

open ABVerify

/- Generic schema showing that any pair of certificates passing `checkUpper` and `checkLower`
   immediately yields the three required benchmark theorems for `AB(5, c)`. -/
section GenericBenchmark

variable (c k : Nat) (hk : 1 ≤ k)
variable (uCert : RawUpperCert) (lCert : RawLowerCert)

theorem ab_5_c_upper (hu : checkUpper 5 c k uCert = true) :
    ∃ strategy : Strategy 5 c, ∀ secret : Code 5 c, solvesWithin strategy secret k :=
  checkUpper_sound uCert hu

theorem ab_5_c_lower (hl : checkLower 5 c (k - 1) lCert = true) :
    ∀ strategy : Strategy 5 c, ∃ secret : Code 5 c, ¬ solvesWithin strategy secret (k - 1) :=
  checkLower_sound lCert hl

theorem ab_5_c_exact (hk : 1 ≤ k) (hu : checkUpper 5 c k uCert = true)
    (hl : checkLower 5 c (k - 1) lCert = true) :
    AB 5 c = k :=
  verify_ab_exact hk uCert lCert hu hl

end GenericBenchmark

end ABVerify.Benchmark
