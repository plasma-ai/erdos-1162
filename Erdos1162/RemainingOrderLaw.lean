module

public import Erdos1162.RemainingCases
public import Erdos1162.FinalAssembly

/-!
# Order law reduced to the remaining subgroups

`subgroupCountUpperBound_iff_remaining` shows that the total upper bound `SubgroupCountUpperBound`
is equivalent to `RemainingSubgroupsNegligible`. Assuming that hypothesis,
`subgroup_order_gaussian_of_remaining_count` gives the Gaussian limit law for `log₂|H|` of a
uniformly random subgroup `H` of `S_n`, centered at `center n (r n)` with scale `r n/√24`, where for
each `n ≥ 2` the number `r n` is the positive solution of `⌊n/2⌋ = r/2 + r²/3 + r⁴/96`.
-/

@[expose] public section

open Filter ProbabilityTheory

namespace Erdos1162

/-- The total upper bound is equivalent to negligibility of the remaining labelled subgroups. -/
theorem subgroupCountUpperBound_iff_remaining : SubgroupCountUpperBound ↔ RemainingSubgroupsNegligible :=
  subgroupCountingAsymptotic_iff_upper.symm.trans subgroupCountingAsymptotic_iff_remaining

/-- The challenge for the uniform law on all actual subgroups, reduced to the residual count. -/
theorem subgroup_order_gaussian_of_remaining_count (h : RemainingSubgroupsNegligible)
    (r : ℕ → ℝ) (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian_of_count_upper (subgroupCountUpperBound_iff_remaining.mpr h) r hpos hsaddle t

end Erdos1162
