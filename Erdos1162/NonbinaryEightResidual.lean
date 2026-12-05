module

public import Erdos1162.FourPairFlipSupport
public import Erdos1162.SmallKernelEightComparator
public import Erdos1162.EvenTwoLabelComparator
import all Erdos1162.OddComparatorFrontier
import all Erdos1162.OutsideEvenOrbitRecognition

/-!
# Residual nonbinary eight-point actions

`hasTwoLabelComparator_of_four_pair_block` gives `U ≤ S₈` a comparator saving two labels when its
action on four translates has kernel of order at most two. `small_four_pair_orbit_polynomial` gives
all polynomial forward bounds for `HasSmallFourPairOrbit` in both parities. If a subgroup has a
nonbinary nonalternating eight-point orbit and has neither a bounded semisimple cover action nor a
bounded two-label comparator at cutoff `9`, `nonbinary_eight_residual_axes` finds such an orbit with
a primitive affine action, four pairs with flip kernel of order `8` or `16`, or two quartets, with
four-label factor `A₄` or `S₄` in both imprimitive cases.
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- If a set has four translates and the action on them has kernel of order at most two,
the eight-point action has a six-label comparator. -/
theorem hasTwoLabelComparator_of_four_pair_block
    (U : Subgroup (Perm (Fin 8))) {B : Set (Fin 8)} (hs : Nat.card (blockSystem U B) = 4)
    (hK : Nat.card (MulAction.toPermHom U (blockSystem U B)).ker ≤ 2) : HasTwoLabelComparator U := by
  let e := Finite.equivFinOfCardEq hs
  let f := numberedPermHom U e
  have hk : f.ker = (MulAction.toPermHom U (blockSystem U B)).ker := by
    ext g
    change e.permCongrHom (MulAction.toPermHom U (blockSystem U B) g) = 1 ↔ _
    rw [← map_one e.permCongrHom,e.permCongrHom.injective.eq_iff]
    rfl
  apply hasTwoLabelComparator_of_small_four_pair_kernel U f.range f.rangeRestrict f.rangeRestrict_surjective
  rwa [MonoidHom.ker_rangeRestrict,hk]

/-- A marked eight-point action with a four-block top and at most two flips in its kernel. -/
def HasSmallFourPairOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n) (B : Set (Fin 8)),
    IsPretransitive U (Fin 8) ∧ InducesLocalAction H u U ∧ IsMinimalBlock U (0 : Fin 8) B ∧
      Nat.card (blockSystem U B) = 4 ∧
      Nat.card (MulAction.toPermHom U (blockSystem U B)).ker ≤ 2

/-- The whole small-kernel four-pair family has arbitrary polynomial saving in
each ambient parity, independently of the exterior action. -/
theorem small_four_pair_orbit_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ => HasSmallFourPairOrbit) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasSmallFourPairOrbit) := by
  have h (n : ℕ) (H : Subgroup (Perm (Fin n))) (hH : HasSmallFourPairOrbit H) :
      HasBoundedTwoLabelComparator 9 H := by
    obtain ⟨U,u,B,_,hu,_,hs,hK⟩ := hH
    exact ⟨⟨8,by decide⟩,U,hasTwoLabelComparator_of_four_pair_block U hs hK,u,hu⟩
  exact ⟨(even_bounded_two_label_comparator_polynomial 9).mono (fun n _ => h n),
    (odd_bounded_two_label_comparator_polynomial 9).mono (fun n _ => h n)⟩

/-- After the two checked comparison families are removed, the possible local
actions are regular affine, four pairs with a larger flip kernel, or two quartets. -/
theorem nonbinary_eight_residual_axes {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasNonbinaryNonalternatingOrbit 8 H) (hS : ¬ HasBoundedSemisimpleCoverAction 9 H)
    (hC : ¬ HasBoundedTwoLabelComparator 9 H) :
    ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n) (_ht : IsPretransitive U (Fin 8)),
      InducesLocalAction H u U ∧ ¬ IsPGroup 2 U ∧ ¬ alternatingGroup (Fin 8) ≤ U ∧
      ((IsPreprimitive U (Fin 8) ∧ ∃ M : Subgroup U, M.Normal ∧ IsMulCommutative M ∧
          Nat.card M = 8 ∧ (∀ m : M, m^2 = 1) ∧ ∀ x : Fin 8, Function.Bijective (fun m : M => m • x)) ∨
        ∃ B : Set (Fin 8), IsMinimalBlock U (0 : Fin 8) B ∧
          ((Nat.card B = 2 ∧ (Nat.card (MulAction.toPermHom U (blockSystem U B)).ker = 8 ∨
            Nat.card (MulAction.toPermHom U (blockSystem U B)).ker = 16) ∧
            ∃ e : blockSystem U B ≃ Fin 4,
              numberedGroup (inducedGroup U (blockSystem U B)) e =
                alternatingGroup (Fin 4) ∨
              numberedGroup (inducedGroup U (blockSystem U B)) e = ⊤) ∨
          (Nat.card (blockSystem U B) = 2 ∧ ∃ e : B ≃ Fin 4,
            numberedGroup (inducedGroup (stabilizer U B) B) e = alternatingGroup (Fin 4) ∨
            numberedGroup (inducedGroup (stabilizer U B) B) e = ⊤))) := by
  obtain ⟨U,u,ht,hu,hn,ha⟩ := h
  let := ht
  refine ⟨U,u,ht,hu,hn,ha,?_⟩
  by_cases hp : IsPreprimitive U (Fin 8)
  · rcases primitive_eight_strict_or_affine U hp with hs | ⟨M,hN,_,hc,h8,he,hreg,_⟩
    · exact False.elim (hS ⟨8,by decide,U,hs,u,hu⟩)
    · exact Or.inl ⟨hp,M,hN,hc,h8,he,hreg⟩
  obtain ⟨B,hB,hh | hh⟩ := nonbinary_eight_imprimitive_block_images U hn hp
  · obtain ⟨hf,e,he⟩ := hh
    have hs := (Nat.card_congr e).trans (Nat.card_fin 4)
    by_cases hk : Nat.card (MulAction.toPermHom U (blockSystem U B)).ker ≤ 2
    · exact False.elim (hC ⟨⟨8,by decide⟩,U,hasTwoLabelComparator_of_four_pair_block U hs hk,u,hu⟩)
    have ha' : alternatingGroup (Fin 4) ≤
        numberedGroup (inducedGroup U (blockSystem U B)) e :=
      he.elim (fun h => le_of_eq h.symm) (fun h => h ▸ le_top)
    have hne := four_pair_kernel_card_ne_four U hB hf e ha'
    have hd := four_pair_top_kernel_card_dvd U hB hf hs
    have hlt := Nat.le_of_dvd (by decide : 0 < 16) hd
    have hc : ∀ k : Fin 17, k.val ∣ 16 → k.val ≠ 4 → 2 < k.val → k.val = 8 ∨ k.val = 16 := by
      decide +kernel
    exact Or.inr ⟨B,hB,Or.inl ⟨hf,hc ⟨_,Nat.lt_succ_of_le hlt⟩ hd hne (Nat.lt_of_not_ge hk),e,he⟩⟩
  · exact Or.inr ⟨B,hB,Or.inr hh⟩

end Erdos1162

/-- info: 'Erdos1162.small_four_pair_orbit_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.small_four_pair_orbit_polynomial

/-- info: 'Erdos1162.nonbinary_eight_residual_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonbinary_eight_residual_axes
