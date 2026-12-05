module

import Solution
import Erdos1162.AbelianizationOrder
import Erdos1162.ActualOrbitCutoff
import Erdos1162.AggregateOrbitFibres
import Erdos1162.BenchmarkQuadraticUpper
import Erdos1162.BinaryDegreeThirtyTwoSmallDerivedNormalF
import Erdos1162.BinaryFixedWordBoundary
import Erdos1162.BinaryFixedWordNormalF32
import Erdos1162.BinaryOrderMarker
import Erdos1162.BinaryQuotientCaseIWord
import Erdos1162.BinaryRankNineElementaryWidth
import Erdos1162.BinaryRankNineNormalWidthReduction
import Erdos1162.BinaryRankTenElementaryWidth
import Erdos1162.BlockKernelSaturation
import Erdos1162.BoundedCoarseCountFromBinaryWords
import Erdos1162.BoundedNilpotentCount
import Erdos1162.BoundedPrimitivePredecessor
import Erdos1162.BoundedSemisimpleCover
import Erdos1162.CanonicalBinaryHistoryClosure
import Erdos1162.ComparedOrbitDeletion
import Erdos1162.CountingRemainderParity
import Erdos1162.CyclicFourSupportRecovery
import Erdos1162.DegreeEightFullShortCosetRows
import Erdos1162.DegreeEightOrdinaryRank
import Erdos1162.DerivedSuffixNormalBudget
import Erdos1162.ElementarySixteenBlockNormalGeneration
import Erdos1162.EvenPrimitivePredecessor
import Erdos1162.EvenRemainderBoundedCutoff
import Erdos1162.FixedPointDeletion
import Erdos1162.LargeOrbitFibres
import Erdos1162.LargeTransitiveOrbitCount
import Erdos1162.LocalOrderTransfer
import Erdos1162.MinimalBlockDeletion
import Erdos1162.MixedPacketPlacement
import Erdos1162.NativeBoundedCounting
import Erdos1162.NativeSharpCounting
import Erdos1162.NilpotentCountConvolution
import Erdos1162.NonbinaryEightResidual
import Erdos1162.NonaffineBlockDeletion
import Erdos1162.NormalSubgroupPriority
import Erdos1162.OddPrimitivePredecessor
import Erdos1162.OrbitDeletion
import Erdos1162.OrbitKernelCharacters
import Erdos1162.OrbitProductCoarseReduction
import Erdos1162.OrderCoupling
import Erdos1162.OrdinaryCoarseBootstrap
import Erdos1162.OutsideEvenOrbitRecognition
import Erdos1162.PrimitiveOrderDichotomy
import Erdos1162.RegularFiveDeletion
import Erdos1162.RemainingOrderLaw
import Erdos1162.RemainingRecurrence
import Erdos1162.ResidualQuartetRecurrence
import Erdos1162.Saddle
import Erdos1162.SixQuartetDeletion
import Erdos1162.SmallOrbitDeletion
import Erdos1162.SmallOrder
import Erdos1162.SplitPrimeActionDeletion
import Erdos1162.SubdirectNormalGenQuarter
import Erdos1162.ThreeQuartetDeletion
import all Erdos1162.SubspaceProduct
import Erdos1162.UpstreamBenchmark

/-!
# Statement checks for Erdős Problem 1162

Run it on a built library with `lake env lean` on this file.
-/

open Erdos1162 Filter ProbabilityTheory

example : SubgroupCountingAsymptotic :=
  subgroup_count_asymptotic

/-- info: 'Erdos1162.subgroup_count_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_count_asymptotic

example (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian r hpos hsaddle t

/-- info: 'Erdos1162.subgroup_order_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_gaussian

/-- The counting premise and the order distribution both count the actual subgroups of `S_n`. -/
example (hcount : Tendsto
      (fun n : ℕ => (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n)
      atTop (nhds 1))
    (r : ℕ → ℝ) (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n : ℕ =>
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t} : ℝ) /
        Nat.card (Subgroup (Equiv.Perm (Fin n))))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian_of_counting_asymptotic hcount r hpos hsaddle t

/-- The residual estimate is sufficient for the exact challenge with the same saddle and normalization. -/
example (h : RemainingSubgroupsNegligible) (r : ℕ → ℝ) (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian_of_remaining_count h r hpos hsaddle t

/-- info: 'Erdos1162.remainingSubgroupsNegligible_of_weighted_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.remainingSubgroupsNegligible_of_weighted_recurrence

/-- Every degree at least two admits the saddle normalization used by the order theorems. -/
example : ∃ r : ℕ → ℝ, (∀ n ≥ 2, 0 < r n) ∧
    ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96 :=
  exists_saddle_sequence

/-- The denominator in the relative count is positive in every degree. -/
example (n : ℕ) : 0 < subgroupCountBenchmark n := by
  rw [← card_configuration_eq_benchmark]
  exact_mod_cast Nat.card_pos

/-- Degree three includes both the fixed-point and symmetric-orbit markers. -/
example : subgroupCountBenchmark 3 = 8 := by
  rw [subgroupCountBenchmark_eq_finite_sums]
  norm_num [binaryGaussianBinomial, markedCriticalCoefficient, criticalCoefficient,
    Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]

/-- info: 'Erdos1162.canonical_subgroup_order_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.canonical_subgroup_order_gaussian

/-- info: 'Erdos1162.subgroup_order_count_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_count_lower

example (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * subgroupCountBenchmark n ≤
      (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) :=
  subgroup_count_benchmark_lower δ hδ

/-- info: 'Erdos1162.subgroup_count_benchmark_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_count_benchmark_lower

/-- info: 'Erdos1162.subgroupCountingAsymptotic_iff_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroupCountingAsymptotic_iff_upper

/-- info: 'Erdos1162.subgroup_order_gaussian_of_counting_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_gaussian_of_counting_asymptotic

/-- info: 'Erdos1162.subgroup_order_gaussian_of_count_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_gaussian_of_count_upper

/-- info: 'Erdos1162.subgroupCountingAsymptotic_of_exponential_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroupCountingAsymptotic_of_exponential_bound

/-- info: 'Erdos1162.fraction_negligibleSubgroupCases_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.fraction_negligibleSubgroupCases_tendsto

/-- info: 'Erdos1162.abelian_subgroup_fraction_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.abelian_subgroup_fraction_tendsto_zero

/-- info: 'Erdos1162.smallOrder_fraction_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.smallOrder_fraction_tendsto_zero

/-- info: 'Erdos1162.highOrder_fraction_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.highOrder_fraction_tendsto_zero

/-- info: 'Erdos1162.subgroupCountUpperBound_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroupCountUpperBound_iff_remaining

/-- info: 'Erdos1162.subgroup_order_gaussian_of_remaining_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_gaussian_of_remaining_count

/-- info: 'Erdos1162.subgroup_order_concentration_count_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_concentration_count_lower

/-- info: 'Erdos1162.subgroup_order_concentration_of_counting_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_concentration_of_counting_asymptotic

/-- info: 'Erdos1162.card_subgroups_fixing_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_subgroups_fixing_point

/-- info: 'Erdos1162.card_subgroups_with_fixed_point_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_subgroups_with_fixed_point_le

/-- info: 'Erdos1162.orbitFibre_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.orbitFibre_moment_le

/-- info: 'Erdos1162.orbitQuotientMap_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.orbitQuotientMap_tail_le

/-- info: 'Erdos1162.largeOrbitFibreCount_quadratic_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.largeOrbitFibreCount_quadratic_deficit

/-- info: 'Erdos1162.subgroup_order_event_coupling_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_order_event_coupling_bound

/-- info: 'Erdos1162.uniformFraction_coupling_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.uniformFraction_coupling_error

/-- info: 'Erdos1162.card_orbitQuotientMap_eq_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_orbitQuotientMap_eq_fibre

/-- info: 'Erdos1162.configuration_two_power_fraction_eq_benchmark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.configuration_two_power_fraction_eq_benchmark

/-- info: 'Erdos1162.card_inducesLocalAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_inducesLocalAction

/-- info: 'Erdos1162.card_subgroups_with_local_action_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_subgroups_with_local_action_le

/-- info: 'Erdos1162.poisson_difference_local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.poisson_difference_local_limit

/-- info: 'Erdos1162.idealOrder_exponent_local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.idealOrder_exponent_local_limit

/-- info: 'Erdos1162.subgroup_exponent_local_limit_of_exponential_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroup_exponent_local_limit_of_exponential_count

/-- info: 'Erdos1162.largeWidthFibreSum_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.largeWidthFibreSum_exponential

/-- info: 'Erdos1162.card_permutation_subgroup_hom_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_permutation_subgroup_hom_le

/-- info: 'Erdos1162.card_small_local_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_small_local_actions_le

/-- info: 'Erdos1162.card_compared_local_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_compared_local_actions_le

/-- info: 'Erdos1162.card_mixed_ternary_packet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_mixed_ternary_packet_le

/-- info: 'Erdos1162.mixed_packet_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.mixed_packet_splits

/-- info: 'Erdos1162.card_hasMixedPacketOver_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_hasMixedPacketOver_le

/-- info: 'Erdos1162.card_hasMixedPacket_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_hasMixedPacket_le

/-- info: 'Erdos1162.OrbitFibre.card_quotientImage_fibre_le_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.OrbitFibre.card_quotientImage_fibre_le_range

/-- info: 'Erdos1162.orbitQuotientMap_le_kernel_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.orbitQuotientMap_le_kernel_order

/-- info: 'Erdos1162.OrbitFibre.card_restrictions_le_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.OrbitFibre.card_restrictions_le_characters
