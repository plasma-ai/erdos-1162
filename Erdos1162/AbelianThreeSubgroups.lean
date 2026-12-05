module

public import Erdos1162.AbelianOrbitCover
public import Erdos1162.PGroupSubgroupCount
public import Erdos1162.AbelianOrbitBudget
public import Erdos1162.BenchmarkDecay
public import Erdos1162.LowRankUpperBound
import Mathlib.Data.SetLike.Fintype

/-!
# Abelian 3-subgroups of the symmetric group

`abelianThreeSubgroupCount n` counts the abelian 3-subgroups of `S_n`. For `n > 0` and
`k = ⌊n/3⌋ + 1`, `abelianThreeSubgroupCount_le` bounds this count by `n^n (n!)^⌊log₂ n⌋ k 3^⌊k²/4⌋`.
Its ratio to `subgroupCountBenchmark n` tends to zero
(`abelianThreeSubgroupCount_div_benchmark_tendsto`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- All abelian 3-subgroups on the numbered points, including every conjugate. -/
noncomputable def abelianThreeSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsMulCommutative H ∧ IsPGroup 3 H}

open AbelianOrbit in
theorem abelianThreeSubgroupCount_le {n : ℕ} (hn : 0 < n) :
    abelianThreeSubgroupCount n ≤ n^n * n.factorial ^ (Nat.log 2 n) *
      ((n / 3 + 1) * 3 ^ ((n / 3 + 1)^2 / 4)) := by
  apply card_subgroups_of_cover
  rintro H ⟨hcomm,hp⟩
  let := hcomm
  obtain ⟨f,t,a,ha,he,h⟩ := exists_cover hn H (regularOrbitImages_of_commutative H) hp
  refine ⟨f, t, (card_subgroups_pGroup_le 3 a he).trans ?_, h⟩
  exact Nat.mul_le_mul (Nat.succ_le_succ ha) (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.succ_le_succ ha) 2)))

/-- The contribution of all abelian 3-subgroups tends to zero relative to the benchmark. -/
theorem abelianThreeSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (abelianThreeSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le
  filter_upwards [eventually_ge_atTop 1, eventually_abelianThree_orbit_budget] with n hn hb
  have hweak : (n/3+1) * 3^((n/3+1)^2/4) ≤ (n/3+2) * 3^((n/3+2)^2/4) := by gcongr <;> omega
  exact ((Nat.mul_le_mul_right _ ((abelianThreeSubgroupCount_le hn).trans (Nat.mul_le_mul_left _ hweak))).trans hb).trans (by
    simpa only [Nat.div_div_eq_div_mul] using pow_le_configuration_card (n/2) (decide (n%2 = 1)))

end Erdos1162
