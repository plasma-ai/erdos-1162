module

public import Erdos1162.QuartetTernaryChart
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.JointCharacterBudget
public import Erdos1162.ComparedOrbitDeletion

/-!
# Comparison for cyclic actions on triple blocks

Let `U` be transitive with a minimal block of size three, and let one element of `U` cycle all `v`
blocks. Then there are `V ≤ S_v` and `D` with
`|OrbitQuotientMap J U| ≤ D 2^((8/15) b) |OrbitQuotientMap J V|` for every permutation group `J` of
degree `b` (`cyclic_triple_block_quotient_maps_le`). The cycle supplies one separating character on
each of the two compressed wreath layers.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private noncomputable def binaryScalarKernelEquiv :
    (1 : ℤˣ →* PUnit.{1}).ker ≃* Multiplicative (ZMod 2) := by
  have hcard : Nat.card (1 : ℤˣ →* PUnit.{1}).ker = 2 := by
    rw [show (1 : ℤˣ →* PUnit.{1}).ker = ⊤ by ext; simp, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  let : IsCyclic (1 : ℤˣ →* PUnit.{1}).ker := isCyclic_of_prime_card hcard
  exact mulEquivOfCyclicCardEq (by rw [hcard,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])

private theorem binaryScalarKernelEquiv_conj (g : ℤˣ) (k : (1 : ℤˣ →* PUnit.{1}).ker) :
    (binaryScalarKernelEquiv (MulAut.conjNormal g k)).toAdd =
      (Representation.trivial (ZMod 2) PUnit.{1} (ZMod 2)) ((1 : ℤˣ →* PUnit.{1}) g)
        (binaryScalarKernelEquiv k).toAdd := by
  have hk : MulAut.conjNormal g k = k := by
    apply Subtype.ext
    change g*k.val*g⁻¹ = k.val
    rw [mul_comm g,mul_assoc,mul_inv_cancel,mul_one]
  rw [hk]
  rfl

/-- A full cycle on the original triple blocks gives one separating
character on each of the two compressed wreath layers. -/
theorem cyclic_triple_block_quotient_maps_le {w v : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 3) (hblocks : Nat.card (blockSystem U B) = v)
    (g : U) (hg : ∀ i : blockSystem U B, ∃ n : ℕ, (g^n) • blockSystem.baseBlock U B = i) :
    ∃ (V : Subgroup (Perm (Fin v))) (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let e := Finite.equivFinOfCardEq hsize
  let f := e.permCongrHom.toMonoidHom.comp (inducedGroup (stabilizer U B) B).subtype
  let L := f.range
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let φ := f.rangeRestrict
  have hφ : Function.Injective φ := fun a b h => hf (congrArg Subtype.val h)
  have hL : 3 ∣ Nat.card L := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, ← hsize,
      ← index_stabilizer_of_transitive (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)]
    exact (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)).index_dvd_card
  let ρ₀ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let ρ := (WreathProduct.map φ).comp ρ₀
  have hρ : Function.Injective ρ := by
    intro a b h
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext
    · funext i
      exact hφ (congrArg (fun z => z.left i) h)
    · have hright := congrArg (fun z => z.right) h
      exact hright
  let σ := Perm.sign.comp L.subtype
  let ψ : ℤˣ →* PUnit.{1} := 1
  let K₃ := ((WreathProduct.map σ).comp ρ).ker
  let R := U ⧸ K₃
  let ρ₁ := QuotientGroup.kerLift ((WreathProduct.map σ).comp ρ)
  let π₃ : U →* R := QuotientGroup.mk' K₃
  let K₂ := ((WreathProduct.map ψ).comp ρ₁).ker
  let T := R ⧸ K₂
  let π₂ : R →* T := QuotientGroup.mk' K₂
  let ρ₂ := QuotientGroup.kerLift ((WreathProduct.map ψ).comp ρ₁)
  let τ := Representation.trivial (ZMod 2) PUnit.{1} (ZMod 2)
  have hcycle₃ (i : blockSystem U B) :
      ∃ n : ℕ, (ρ₁ (π₃ g)).right^n • blockSystem.baseBlock U B = i := by
    obtain ⟨n,hn⟩ := hg i
    refine ⟨n,?_⟩
    change (toInducedGroup U (blockSystem U B) g)^n • blockSystem.baseBlock U B = i
    rw [← map_pow,toInducedGroup_smul]
    exact hn
  have hcycle₂ (i : blockSystem U B) :
      ∃ n : ℕ, (ρ₂ (π₂ (π₃ g))).right^n • blockSystem.baseBlock U B = i :=
    hcycle₃ i
  have hgen₃ := (cyclic_wreath_scalar_uniform ρ₁ quartetTernaryRepresentation (π₃ g)
    (blockSystem.baseBlock U B) hcycle₃).2
  have hgen₂ := (cyclic_wreath_scalar_uniform ρ₂ τ (π₂ (π₃ g)) (blockSystem.baseBlock U B)
    hcycle₂).2
  let e₃ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K₃)).trans
    (elementaryWreathKernelEquiv ρ σ (quartetTernaryKernelEquiv L hL)
      quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL) hρ)
  let e₂ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K₂)).trans
    (elementaryWreathKernelEquiv ρ₁ ψ binaryScalarKernelEquiv τ
      binaryScalarKernelEquiv_conj
      (QuotientGroup.kerLift_injective ((WreathProduct.map σ).comp ρ)))
  let : IsMulCommutative π₃.ker := isMulCommutative_iff.mpr fun a b =>
    e₃.injective ((map_mul e₃ a b).trans ((mul_comm _ _).trans (map_mul e₃ b a).symm))
  let : IsMulCommutative π₂.ker := isMulCommutative_iff.mpr fun a b =>
    e₂.injective ((map_mul e₂ a b).trans ((mul_comm _ _).trans (map_mul e₂ b a).symm))
  have hsep₃ := elementary_wreath_separates_of_ambient_dual ρ σ (quartetTernaryKernelEquiv L hL)
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL) hρ hgen₃
  have hsep₂ := elementary_wreath_separates_of_ambient_dual ρ₁ ψ binaryScalarKernelEquiv τ
    binaryScalarKernelEquiv_conj (QuotientGroup.kerLift_injective ((WreathProduct.map σ).comp ρ))
    hgen₂
  let eTop := Finite.equivFinOfCardEq hblocks
  let l := eTop.permCongrHom.toMonoidHom.comp
    ((inducedGroup U (blockSystem U B)).subtype.comp (wreathTopHom ρ₂))
  have hl : Function.Injective l := by
    intro a b h
    apply QuotientGroup.kerLift_injective ((WreathProduct.map ψ).comp ρ₁)
    apply SemidirectProduct.ext
    · funext i
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      exact eTop.permCongrHom.injective h
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups π₃) * Nat.card π₃.ker ^ Group.rank R
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π₂) * Nat.card π₂.ker ^ Group.rank T
  let d := Nat.card U
  let C := 2^d*3^d
  refine ⟨l.range,D₃*D₂*C,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hcap,hM₂,hM₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hR : Nat.card R ≤ d :=
    Nat.card_le_card_of_surjective π₃ (QuotientGroup.mk'_surjective K₃)
  have hT : Nat.card T ≤ d :=
    (Nat.card_le_card_of_surjective π₂ (QuotientGroup.mk'_surjective K₂)).trans hR
  have h₃ := quotient_maps_le_of_exterior_character_bound π₃ (QuotientGroup.mk'_surjective K₃)
    J hsep₃ (M := M₃) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcap _ hle (hi.trans hR)).2)
  have h₂ := quotient_maps_le_of_exterior_character_bound π₂ (QuotientGroup.mk'_surjective K₂)
    J hsep₂ (M := M₂) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcap _ hle (hi.trans hT)).1)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hl)] at h₂
  have hprod : Nat.card (OrbitQuotientMap J U) ≤
      D₃*D₂*C*(A₂*A₃)*Nat.card (OrbitQuotientMap J l.range) := by
    have hM : M₂*M₃ ≤ C*(A₂*A₃) := (Nat.mul_le_mul hM₂ hM₃).trans_eq (by dsimp only [C]; ring)
    have H₃ : Nat.card (OrbitQuotientMap J U) ≤ D₃*M₃*Nat.card (OrbitQuotientMap J R) := by
      simpa only [D₃,pow_one] using h₃
    have H₂ : Nat.card (OrbitQuotientMap J R) ≤ D₂*M₂*Nat.card (OrbitQuotientMap J l.range) := by
      simpa only [D₂,pow_one] using h₂
    apply H₃.trans ((Nat.mul_le_mul_left _ H₂).trans _)
    rw [show D₃*M₃*(D₂*M₂*Nat.card (OrbitQuotientMap J l.range)) =
      D₃*D₂*(M₂*M₃)*Nat.card (OrbitQuotientMap J l.range) by ac_rfl, mul_assoc (D₃*D₂) C]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  apply (show _ ≤ ((D₃*D₂*C:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)*Nat.card (OrbitQuotientMap J l.range) by
    exact_mod_cast hprod).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint)
      (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

end Erdos1162

/-- info: 'Erdos1162.cyclic_triple_block_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.cyclic_triple_block_quotient_maps_le
