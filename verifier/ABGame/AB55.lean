import ABGame.Capacity

namespace ABGame.AB55

private def strategy55 : String :=
  include_str "../../ab5/out/strategy_5_5.txt"

private def refutation55 : String :=
  include_str "../../ab5/out/refutation_5_5_1A4B_k4.cert"

/-- Upper bound `AB 5 5 ≤ 6` verified from `ab5/out/strategy_5_5.txt`.
Uses `native_decide` (`Lean.ofReduceBool`) for certificate parsing and replay;
`fileUpperCheck_sound` itself is proved purely in the Lean kernel. -/
theorem upper55 : Upper 5 5 6 :=
  fileUpperCheck_sound (firstCode (by decide)) strategy55 (by native_decide)

/-- Lower bound `Lower 5 5 5` (i.e. `AB 5 5 ≥ 6`) verified from `ab5/out/refutation_5_5_1A4B_k4.cert`.
Uses `native_decide` (`Lean.ofReduceBool`) for certificate parsing, orbit coverage, and `m2`/`m3`
capacity recomputation; `checkK4Refutation_sound` itself is proved purely in the Lean kernel
for arbitrary `p ≤ c`. -/
theorem lower55 : Lower 5 5 5 :=
  checkK4Refutation_sound (p := 5) (c := 5) (by decide) (1, 4) refutation55 (by native_decide)

/-- End-to-end exact worst-case theorem: `AB 5 5 = 6`. -/
theorem ab55_eq : AB 5 5 = 6 :=
  ab_eq_of_bounds (by decide) upper55 lower55

#print axioms upper55
#print axioms lower55
#print axioms ab55_eq

end ABGame.AB55
