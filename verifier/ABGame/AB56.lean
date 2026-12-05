import ABGame.Capacity

namespace ABGame.AB56

private def strategy56 : String :=
  include_str "../../ab5/out/strategy_5_6.txt"

private def refutation56 : String :=
  include_str "../../ab5/out/refutation_5_6_0A4B_k4.cert"

/-- Upper bound `AB 5 6 ≤ 6` verified from `ab5/out/strategy_5_6.txt`.
Uses `native_decide` for certificate parsing and replay;
`fileUpperCheckFast_sound` itself is proved purely in the Lean kernel. -/
theorem upper56 : Upper 5 6 6 :=
  fileUpperCheckFast_sound (firstCode (by decide)) strategy56 (by native_decide)

/-- Lower bound `Lower 5 6 5` (i.e. `AB 5 6 ≥ 6`) verified from `ab5/out/refutation_5_6_0A4B_k4.cert`.
Uses `native_decide` for certificate parsing, orbit coverage, and `m2`/`m3` capacity recomputation;
`checkK4Refutation_sound` itself is proved purely in the Lean kernel for arbitrary `p ≤ c`. -/
theorem lower56 : Lower 5 6 5 :=
  checkK4Refutation_sound (p := 5) (c := 6) (by decide) (0, 4) refutation56 (by native_decide)

/-- End-to-end exact worst-case theorem: `AB 5 6 = 6`. -/
theorem ab56_eq : AB 5 6 = 6 :=
  ab_eq_of_bounds (by decide) upper56 lower56

#print axioms upper56
#print axioms lower56
#print axioms ab56_eq

end ABGame.AB56
