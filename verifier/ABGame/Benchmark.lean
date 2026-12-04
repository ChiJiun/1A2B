import ABGame.TreeFile

namespace ABGame.Benchmark

private def strategy59 : String :=
  include_str "../../ab59/out/strategy7_tree.txt"

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem upper59 : Upper 5 9 7 :=
  fileUpperCheck_sound (firstCode (by decide)) strategy59 (by native_decide)

theorem ab59_le : AB 5 9 ≤ 7 := ab_le upper59

theorem ab59_eq_of_lower (lower : Lower 5 9 6) : AB 5 9 = 7 :=
  ab_eq_of_bounds (by decide) upper59 lower

#print axioms ab59_le

end ABGame.Benchmark
