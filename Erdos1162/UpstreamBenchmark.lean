module

public import Erdos1162.CountingFormula
public import Erdos1162.SubspaceProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite form of the benchmark and the counting hypothesis

Write `R = ⌊n/2⌋`. The factor `markedCriticalCoefficient n` equals `criticalCoefficient R`, with
`criticalCoefficient (R - 1) / 6` added when `n` is odd and `R > 0`. Multiplying this factor by `n!`
and the sum of `binaryGaussianBinomial R k` over `0 ≤ k ≤ R` gives the benchmark
(`subgroupCountBenchmark_eq_finite_sums`), and the exponential relative-error estimate in Sarid's
Theorem 1.3 implies `SubgroupCountingAsymptotic`
(`subgroupCountingAsymptotic_of_exponential_bound`).
-/

@[expose] public section

open Filter PowerSeries
open scoped Topology

namespace Erdos1162

/-- In odd degree, the optional marker uses one unit of rank and has weight one sixth. -/
def markedCriticalCoefficient (n : ℕ) : ℚ :=
  criticalCoefficient (n / 2) +
    if n % 2 = 1 ∧ 0 < n / 2 then criticalCoefficient (n / 2 - 1) / 6 else 0

private theorem coeff_marker (ε : Bool) (R : ℕ) (f : PowerSeries ℝ) :
    coeff R ((1 + C (1 / 6 : ℝ) * X) ^ ε.toNat * f) = coeff R f +
      if ε = true ∧ 0 < R then coeff (R - 1) f / 6 else 0 := by
  cases ε with
  | false => simp
  | true =>
    simp only [Bool.toNat_true, pow_one, true_and, add_mul, one_mul, map_add, mul_assoc,
      coeff_C_mul]
    rw [mul_comm X f, ← pow_one (X : PowerSeries ℝ), coeff_mul_X_pow']
    split_ifs <;> first | omega | ring

/-- The real generating-function benchmark is Sarid's finite rational expression,
including the convention at rank zero. -/
theorem subgroupCountBenchmark_eq_finite_sums (n : ℕ) :
    subgroupCountBenchmark n =
      (n.factorial : ℝ) *
      ((∑ k ∈ Finset.range (n / 2 + 1), binaryGaussianBinomial (n / 2) k : ℚ) : ℝ) *
      (markedCriticalCoefficient n : ℝ) := by
  let ε := decide (n % 2 = 1)
  have hε : ε.toNat = n % 2 := by
    have h : 2 * (n / 2) + ε.toNat = n := degree_from_rank_parity n
    omega
  have hq : (Nat.card (Submodule (ZMod 2) (Fin (n / 2) → ZMod 2)) : ℝ) =
      ((∑ k ∈ Finset.range (n / 2 + 1), binaryGaussianBinomial (n / 2) k : ℚ) : ℝ) := by
    exact_mod_cast binarySubspaceCount_eq_gaussian_sum (n / 2)
  rw [subgroupCountBenchmark, hq, ← hε, coeff_marker, coeff_profile_series_unmarked,
    coeff_profile_series_unmarked, markedCriticalCoefficient]
  simp only [ε, decide_eq_true_eq, Rat.cast_add, apply_ite Rat.cast, Rat.cast_div,
    Rat.cast_zero, Rat.cast_ofNat]

/-- The exponential relative-error estimate in Sarid's Theorem 1.3 implies the count hypothesis
needed by the Gaussian order theorem. -/
theorem subgroupCountingAsymptotic_of_exponential_bound
    (h : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      |(Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) /
        ((n.factorial : ℝ) *
          ((∑ k ∈ Finset.range (n / 2 + 1), binaryGaussianBinomial (n / 2) k : ℚ) : ℝ) *
          (markedCriticalCoefficient n : ℝ)) - 1| ≤ K * (2 : ℝ) ^ (-c * n)) :
    SubgroupCountingAsymptotic := by
  obtain ⟨c, K, hc, _, N, _, hb⟩ := h
  have he : Tendsto (fun n : ℕ => -c * (n : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc)
  have hdec : Tendsto (fun n : ℕ => K * (2 : ℝ) ^ (-c * n)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp he).const_mul K
  unfold SubgroupCountingAsymptotic
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hdec
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Real.dist_eq, subgroupCountBenchmark_eq_finite_sums] using hb n hn

end Erdos1162
