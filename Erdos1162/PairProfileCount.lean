module

public import Erdos1162.ProfileCountBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pair layouts against the subgroup benchmark

`pairLayoutSubspaceCount R ε` counts layouts of `R` pairs, with `ε` recording an extra point,
together with a binary subspace on the pairs. Replacing two pairs by a Klein four-group block
multiplies the layouts by `(k+2)(k+1)/6`, so `pairLayoutSubspaceCount_mul_le` bounds the count at
rank `k+2` by `6/((k+2)(k+1))` times `|LabelledConfiguration (k+2) ε|`, and
`pairLayoutSubspaceCount_div_benchmark_tendsto` shows that its ratio to `subgroupCountBenchmark n`
tends to zero over both parities.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- A maximal matching has one two-point block per unit of binary rank. -/
def pairProfile (R : ℕ) : OrbitProfile := ((((0, 0), R), 0), false)

/-- The number of maximal matching layouts with one binary subspace on the pairs. -/
noncomputable def pairLayoutSubspaceCount (R : ℕ) (ε : Bool) : ℕ :=
  Nat.card (ProfileLayout ε (pairProfile R)) * Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))

/-- Replacing two pairs by a Klein four-group block increases the number of layouts by
`(k+2)(k+1)/6`, while the number of binary subspaces stays the same. -/
theorem pairLayoutSubspaceCount_mul_le (k : ℕ) (ε : Bool) :
    (pairLayoutSubspaceCount (k+2) ε : ℝ) * (k+2) * (k+1) ≤
      6 * Nat.card (LabelledConfiguration (k+2) ε) := by
  let p : OrbitProfile := ((((0, 1), k), 0), false)
  have hp : p ∈ profileFiber (k+2) ε := by simp [p, profileRank, lightDegree]
  have hq : pairProfile (k+2) ∈ profileFiber (k+2) ε := by simp [pairProfile, profileRank, lightDegree]
  let U := Submodule (ZMod 2) (Fin (k+2) → ZMod 2)
  have hle := profileContribution_le_configurationCount hp
  have hw : profileWeight (pairProfile (k+2)) * (k+2) * (k+1) = 6 * profileWeight p := by
    simp [pairProfile, p, profileWeight, orbitWeight, Nat.factorial_succ, pow_succ]
    field_simp
    ring
  rw [pairLayoutSubspaceCount, Nat.cast_mul, card_profileLayout hq]
  change _ * (Nat.card U : ℝ) * _ * _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 6),
    congrArg (fun x : ℝ => (Nat.factorial (2 * (k + 2) + ε.toNat) : ℝ) * Nat.card U * x) hw]

/-- The relative size of the full matching and subspace count tends to zero over both parities. -/
theorem pairLayoutSubspaceCount_div_benchmark_tendsto :
    Tendsto (fun n => (pairLayoutSubspaceCount (n/2) (decide (n%2 = 1)) : ℝ) / subgroupCountBenchmark n)
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (n / 2 : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2*b, fun n hn => by omega⟩
  have hd : Tendsto (fun n : ℕ => (6 : ℝ) * ((n / 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hr)).const_mul (6 : ℝ)
  apply squeeze_zero' _ _ hd
  · filter_upwards with n
    rw [← card_configuration_eq_benchmark]
    positivity
  · filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨k, hk⟩ : ∃ k, n / 2 = k + 2 := ⟨n/2-2, by omega⟩
    have hpos : (0 : ℝ) < subgroupCountBenchmark n := by
      rw [← card_configuration_eq_benchmark]
      exact_mod_cast Nat.card_pos
    have h := pairLayoutSubspaceCount_mul_le k (decide (n%2 = 1))
    have hc := card_configuration_eq_benchmark n
    rw [hk] at hc
    rw [hc] at h
    have hge : (1 : ℝ) ≤ k + 1 := le_add_of_nonneg_left (by positivity)
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by exact_mod_cast (show 0 < n/2 by omega))]
    rw [hk, Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [h, mul_le_mul_of_nonneg_left hge (by positivity :
      0 ≤ (pairLayoutSubspaceCount (k+2) (decide (n%2 = 1)) : ℝ) * (k + 2))]

end Erdos1162
