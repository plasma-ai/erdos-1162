module

public import Erdos1162.CyclicTripleBlockComparison
public import Erdos1162.MultiplicativeShortOrbitComparison
public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.OddZeroDefectPredecessorBudget
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.FiveActionDeletion
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring

/-!
# Forward rows for cyclic triple-block actions

For a transitive `U` with a minimal block of size three, at least four blocks and an element cycling
all of them, the subgroups with a marked orbit with local action `U` have family ratio eventually at
most a constant times `2^(-n/256)/n` times the sum of the total ratios in smaller degrees
(`cyclic_triple_block_local_forward_row`). A prime number of blocks provides such a cycle
(`IsMinimalBlock.exists_cycle_of_prime_block_count`), and the marked orbits of this kind below a
width cutoff satisfy the even and odd polynomial forward bounds
(`bounded_cyclic_triple_block_polynomial`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- A triple-block action with a full cycle on at least four blocks has a
forward row on strictly smaller degrees, in both ambient parities. -/
theorem cyclic_triple_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 3) (hv : 4 ≤ Nat.card (blockSystem U B))
    (g : U) (hg : ∀ i : blockSystem U B, ∃ n : ℕ, (g^n) • blockSystem.baseBlock U B = i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let v := Nat.card (blockSystem U B)
  have hw : w = 3*v := by
    symm
    simpa only [hsize,Nat.card_fin,v] using hB.card_mul_card_blockSystem
  obtain ⟨V,D,hV⟩ := cyclic_triple_block_quotient_maps_le U hB hsize (v := v) rfl g hg
  have hvR : (4:ℝ) ≤ v := by exact_mod_cast hv
  apply multiplicative_short_orbit_comparison_forward_row (by omega) U V D (8/15)
    (Nat.cast_nonneg D) (by norm_num) _ hV
  rw [show (w-v)/2 = v by omega]
  linarith only [hvR]

/-- A transitive action on a prime number of original blocks has a full
cycle on those blocks. -/
theorem IsMinimalBlock.exists_cycle_of_prime_block_count {w : ℕ}
    {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (_hB : IsMinimalBlock U x B)
    (hp : (Nat.card (blockSystem U B)).Prime) :
    ∃ g : U, ∀ i : blockSystem U B, ∃ k : ℕ, (g^k) • blockSystem.baseBlock U B = i := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let top := MulAction.toPermHom U (blockSystem U B)
  let Q := top.range
  let : IsPretransitive Q (blockSystem U B) := ⟨fun i j => by
    obtain ⟨u,hu⟩ := exists_smul_eq U i j
    exact ⟨top.rangeRestrict u,hu⟩⟩
  have hdiv : Nat.card (blockSystem U B) ∣ Nat.card Q := by
    rw [← index_stabilizer_of_transitive Q (blockSystem.baseBlock U B)]
    exact (stabilizer Q (blockSystem.baseBlock U B)).index_dvd_card
  let : Fact (Nat.Prime (Nat.card (blockSystem U B))) := ⟨hp⟩
  obtain ⟨q,hq⟩ := exists_prime_orderOf_dvd_card' (Nat.card (blockSystem U B)) hdiv
  have horder : orderOf q.val = Fintype.card (blockSystem U B) := by
    rw [Subgroup.orderOf_coe,hq,Nat.card_eq_fintype_card]
  have hpF : (Fintype.card (blockSystem U B)).Prime := by simpa only [Nat.card_eq_fintype_card] using hp
  have hc := Perm.isCycle_of_prime_order'' hpF horder
  have hfull : q.val.support = Finset.univ :=
    Finset.eq_univ_of_card _ (hc.orderOf.symm.trans horder)
  obtain ⟨g,hg⟩ := q.property
  refine ⟨g,fun i => ?_⟩
  have moved (j : blockSystem U B) : q.val j ≠ j :=
    Perm.mem_support.mp (by rw [hfull]; exact Finset.mem_univ j)
  obtain ⟨k,hk⟩ := hc.exists_pow_eq (moved (blockSystem.baseBlock U B)) (moved i)
  refine ⟨k,?_⟩
  change top (g^k) (blockSystem.baseBlock U B) = i
  rw [map_pow,hg]
  exact hk

/-- A local action has an original minimal triple block, and one of its
elements cycles all the blocks, of which there are at least four. -/
def CyclicTripleBlockLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 3 ∧ 4 ≤ Nat.card (blockSystem U B) ∧
      ∃ g : U, ∀ i : blockSystem U B, ∃ k : ℕ, (g^k) • blockSystem.baseBlock U B = i

/-- A marked orbit of width below the cutoff carries the literal triple-block action. -/
def HasBoundedCyclicTripleBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : Fin W, ∃ U : Subgroup (Perm (Fin w.val)), CyclicTripleBlockLocalAction U ∧
    ∃ u, InducesLocalAction H u U

/-- A cutoff and a prime block count put the actual marked orbit in the
cyclic triple-block family. -/
theorem hasBoundedCyclicTripleBlockAction_of_prime {W n w : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))} [ht : IsPretransitive U (Fin w)]
    {u : Fin w ↪ Fin n} (hu : InducesLocalAction H u U) (hcut : HasOrbitCutoff W H)
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)
    (hblocks : 4 ≤ Nat.card (blockSystem U B)) (hp : (Nat.card (blockSystem U B)).Prime) :
    HasBoundedCyclicTripleBlockAction W H :=
  ⟨⟨w,induced_transitive_width_lt_cutoff u x hu ht hcut⟩,U,
    ⟨ht,x,B,hB,hsize,hblocks,hB.exists_cycle_of_prime_block_count hp⟩,u,hu⟩

/-- The finite menu of cyclic triple-block actions has polynomial saving
in each ambient parity. -/
theorem bounded_cyclic_triple_block_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ => HasBoundedCyclicTripleBlockAction W) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasBoundedCyclicTripleBlockAction W) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // CyclicTripleBlockLocalAction U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have h (t : T) : EvenFamilyPolynomialForwardBound (P t) ∧ OddFamilyPolynomialForwardBound (P t) := by
    obtain ⟨ht,x,B,hB,hsize,hv,g,hg⟩ := t.2.property
    let := ht
    obtain ⟨K,hK,hrow⟩ := cyclic_triple_block_local_forward_row t.2.val hB hsize hv g hg
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num : 0 < (1/256:ℝ))
        (hrow.mono fun _ hr _ => hr),
      exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ)) (hrow.mono fun _ hr _ => hr)⟩
  have cover (n : ℕ) (H : Subgroup (Perm (Fin n))) (hH : HasBoundedCyclicTripleBlockAction W H) :
      ∃ t : T, P t n H := by
    obtain ⟨w,U,hU,u,hu⟩ := hH
    exact ⟨⟨w,U,hU⟩,u,hu⟩
  exact ⟨(even_family_polynomial_exists_finite P fun t => (h t).1).mono (fun n _ => cover n),
    (odd_family_polynomial_exists_finite P fun t => (h t).2).mono (fun n _ => cover n)⟩

end Erdos1162

/-- info: 'Erdos1162.cyclic_triple_block_local_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.cyclic_triple_block_local_forward_row

/-- info: 'Erdos1162.hasBoundedCyclicTripleBlockAction_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasBoundedCyclicTripleBlockAction_of_prime

/-- info: 'Erdos1162.bounded_cyclic_triple_block_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_cyclic_triple_block_polynomial
