import ABGame.TreeFile

namespace ABGame.Benchmark510

/-- The checked AB(5,10) strategy tree, in the repository's legacy line format. -/
private def strategy510 : String :=
  include_str "../../ab5/out/strategy_5_10.txt"

/-
Lean-checked upper bound for AB(5,10).

The certificate is replayed for every legal secret by `fileUpperCheck`; the theorem
itself follows from `fileUpperCheck_sound`. `native_decide` is used only to evaluate
that Boolean checker and therefore adds Lean's native evaluator/compiler to the TCB;
this is not a pure kernel-reduction certificate.
-/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper510 : Upper 5 10 7 :=
  fileUpperCheck_sound (firstCode (by decide)) strategy510 (by native_decide)

theorem ab510_le : AB 5 10 ≤ 7 := ab_le upper510

#print axioms upper510

end ABGame.Benchmark510
