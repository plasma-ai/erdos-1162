module

public import Erdos1162.FinalAssembly

/-!
# Proof of Erdős Problem 1162: counts and orders of subgroups of the symmetric group

Comparator checks the seven theorems in this module against the Mathlib-only
statements in `Challenge.lean`.
-/

@[expose] public section

open Filter ProbabilityTheory

namespace Erdos1162

/-- The number of subgroups of `Equiv.Perm (Fin n)` divided by Sarid's explicit leading term
tends to one. -/
theorem subgroup_count_asymptotic : SubgroupCountingAsymptotic :=
  subgroup_count_asymptotic_proved

/-- For a uniform subgroup of `Equiv.Perm (Fin n)`, the standardized base-two logarithm of
its order converges in distribution to the standard normal law: the cumulative distribution
converges at every real threshold. For `n ≥ 2` the equation in `hsaddle` has exactly one
positive root, so `hpos` and `hsaddle` determine `r n`. -/
theorem subgroup_order_gaussian (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian_proved r hpos hsaddle t

/-- Without an upper count hypothesis, the number of subgroups is eventually at least
`(1 - δ)` times the leading term, for every `δ > 0`. -/
theorem subgroup_count_benchmark_lower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * subgroupCountBenchmark n ≤
      (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) :=
  subgroup_count_benchmark_lower_proved δ hδ

/-- Without an upper count hypothesis, the number of subgroups at or below a normalized
order threshold is eventually at least the Gaussian probability, less any fixed
`δ > 0`, times the leading term. -/
theorem subgroup_order_count_lower (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (((gaussianReal 0 1) (Set.Iic t)).toReal - δ) * subgroupCountBenchmark n ≤
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t} : ℝ) :=
  subgroup_order_count_lower_proved r hpos hsaddle t δ hδ

/-- If the number of subgroups is asymptotic to the leading term, then for a uniform
subgroup the standardized base-two logarithm of its order converges in distribution to
the standard normal law. -/
theorem subgroup_order_gaussian_of_counting_asymptotic (hcount : SubgroupCountingAsymptotic)
    (r : ℕ → ℝ) (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian_of_counting_asymptotic_proved hcount r hpos hsaddle t

/-- Without an upper count hypothesis, the number of subgroups whose base-two log order per
point lies within `ε` of `3/8` is eventually at least `(1 - δ)` times the leading term. -/
theorem subgroup_order_concentration_count_lower (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * subgroupCountBenchmark n ≤
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        |Real.logb 2 (Nat.card H) / n - 3 / 8| < ε} : ℝ) :=
  subgroup_order_concentration_count_lower_proved ε δ hε hδ

/-- If the number of subgroups is asymptotic to the leading term, the base-two log order per
point of a uniform subgroup converges in probability to `3/8`. -/
theorem subgroup_order_concentration_of_counting_asymptotic (hcount : SubgroupCountingAsymptotic)
    (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => fraction n (fun H =>
      |Real.logb 2 (Nat.card H) / n - 3 / 8| < ε)) atTop (nhds 1) :=
  subgroup_order_concentration_of_counting_asymptotic_proved hcount ε hε

end Erdos1162
