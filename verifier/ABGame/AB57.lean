import ABGame.Capacity

namespace ABGame.AB57

private def strategy57 : String :=
  include_str "../../ab5/out/strategy_5_7.txt"

private def refutation57 : String :=
  include_str "../../ab5/out/refutation_5_7_0A3B_k4.cert"

/-- Upper bound `AB 5 7 ≤ 6` verified from `ab5/out/strategy_5_7.txt`.
Uses `native_decide` for certificate parsing and replay;
`fileUpperCheckFast_sound` itself is proved purely in the Lean kernel. -/
theorem upper57 : Upper 5 7 6 :=
  fileUpperCheckFast_sound (firstCode (by decide)) strategy57 (by native_decide)

/-- Lower bound `Lower 5 7 5` (i.e. `AB 5 7 ≥ 6`) verified from `ab5/out/refutation_5_7_0A3B_k4.cert`.
Uses `native_decide` for certificate parsing, orbit coverage, and `m2`/`m3` capacity recomputation;
`checkK4Refutation_sound` itself is proved purely in the Lean kernel for arbitrary `p ≤ c`. -/
theorem lower57 : Lower 5 7 5 :=
  checkK4Refutation_sound (p := 5) (c := 7) (by decide) (0, 3) refutation57 (by native_decide)

/-- End-to-end exact worst-case theorem: `AB 5 7 = 6`. -/
theorem ab57_eq : AB 5 7 = 6 :=
  ab_eq_of_bounds (by decide) upper57 lower57

#print axioms upper57
#print axioms lower57
#print axioms ab57_eq

end ABGame.AB57
