module

public import Erdos1162.PairOrbitMatching
public import Erdos1162.PairProfileCount

/-!
# Negligible count of subgroups with orbits of size at most two

`pairOrbitSubgroupCount_div_benchmark_tendsto` shows that the number of labelled subgroups of `S_n`
whose orbits all have at most two points, divided by `subgroupCountBenchmark n`, tends to zero.
-/

public section

open Filter
open scoped Topology

namespace Erdos1162

/-- Compared to the leading term, the number of labelled subgroups with orbits of size at most two tends to zero. -/
theorem pairOrbitSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // HasOnlyPairOrbits H} : ℝ) /
      subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by rw [← card_configuration_eq_benchmark]; positivity)
    _ pairLayoutSubspaceCount_div_benchmark_tendsto
  intro n
  apply div_le_div_of_nonneg_right (by exact_mod_cast pairOrbitSubgroupCount_le n)
  rw [← card_configuration_eq_benchmark]
  positivity

end Erdos1162
