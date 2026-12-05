module

public import Erdos1162.NonbinaryEightBlockImages
public import Erdos1162.FourPairKernelOrder

/-!
# Flip kernels of order four are excluded for four pairs

Let `U` be a transitive eight-point group with a minimal block of size two, and suppose its action
on the four translates contains `A₄`. A nonconstant flip has at least four distinct conjugate
supports, and `four_pair_kernel_card_ne_four` shows that the kernel of the action on these four
pairs cannot have order four.
-/

public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private abbrev BitRow := Fin 4 → Bool

private def bitOrbit (r : BitRow) : Finset BitRow :=
  ((Finset.univ : Finset (Perm (Fin 4))).filter (fun g => g.sign = 1)).image (fun g : Perm (Fin 4) => r ∘ g)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem nonconstant_bitOrbit : ∀ r : BitRow,
    r ≠ (fun _ => false) → r ≠ (fun _ => true) → 4 ≤ (bitOrbit r).card := by decide +kernel

private theorem two_point_perm_eq {X : Type} [Finite X] (h : Nat.card X = 2)
    (a b : Perm X) (hab : a ≠ 1 ↔ b ≠ 1) : a = b := by
  let e := (Finite.equivFinOfCardEq h).permCongrHom
  apply e.injective
  have he (p : Perm X) : e p ≠ 1 ↔ p ≠ 1 := by rw [← map_one e,e.injective.ne_iff]
  exact (show ∀ a b : Perm (Fin 2), (a ≠ 1 ↔ b ≠ 1) → a = b by decide +kernel) _ _ <|
    (he a).trans (hab.trans (he b).symm)

/-- Under the alternating four-label top, a nonconstant flip has at least
four distinct conjugate supports. Together with the identity this excludes
a kernel of order four. -/
theorem four_pair_kernel_card_ne_four (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B)
    (hf : Nat.card B = 2) (e : blockSystem U B ≃ Fin 4)
    (ha : alternatingGroup (Fin 4) ≤
      numberedGroup (inducedGroup U (blockSystem U B)) e) :
    Nat.card (MulAction.toPermHom U (blockSystem U B)).ker ≠ 4 := by
  classical
  let K := (MulAction.toPermHom U (blockSystem U B)).ker
  obtain ⟨t⟩ : Nonempty (Transversal U hB.canonicalLabelling.baseLabel) := inferInstance
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding t
  have hright (g : K) : (ρ g.val).right = 1 := Subtype.ext (MonoidHom.mem_ker.mp g.property)
  let row (k : K) (i : Fin 4) : Bool := decide ((ρ k.val).left (e.symm i) ≠ 1)
  have hinj : Function.Injective row := by
    intro a b h
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective t
    apply SemidirectProduct.ext _ ((hright a).trans (hright b).symm)
    funext i
    apply Subtype.ext
    apply two_point_perm_eq hf
    have hh := congrFun h (e i)
    change decide ((ρ a.val).left (e.symm (e i)) ≠ 1) = decide ((ρ b.val).left (e.symm (e i)) ≠ 1) at hh
    rw [e.symm_apply_apply] at hh
    have he := decide_eq_decide.mp hh
    change ((ρ a.val).left i).val ≠ (1 : inducedGroup (stabilizer U B) B).val ↔
      ((ρ b.val).left i).val ≠ (1 : inducedGroup (stabilizer U B) B).val
    exact Subtype.val_injective.ne_iff.trans (he.trans Subtype.val_injective.ne_iff.symm)
  have hzero : row 1 = fun _ => false := by
    funext i
    simp only [row,Subgroup.coe_one,map_one,WreathProduct.one_left_apply,ne_self_iff_false,decide_false]
  have hstable (k : K) (g : Perm (Fin 4)) (hg : g.sign = 1) :
      row k ∘ g ∈ Set.range row := by
    have hginv : g⁻¹ ∈ alternatingGroup (Fin 4) :=
      (alternatingGroup (Fin 4)).inv_mem (Equiv.Perm.mem_alternatingGroup.mpr hg)
    obtain ⟨q,hq⟩ := MonoidHom.mem_range.mp (ha hginv)
    obtain ⟨a,hatop⟩ := toInducedGroup_surjective q
    change (ρ a).right = q at hatop
    have hg' (i : Fin 4) : (ρ a).right⁻¹ • e.symm i = e.symm (g i) := by
      apply e.injective
      rw [hatop,e.apply_symm_apply]
      have he := congrArg (fun p : Perm (Fin 4) => p⁻¹) hq
      change (e.permCongrHom (q : Perm (blockSystem U B)))⁻¹ = (g⁻¹)⁻¹ at he
      rw [← map_inv,inv_inv] at he
      exact DFunLike.congr_fun he i
    refine ⟨MulAut.conjNormal a k,?_⟩
    funext i
    change decide ((ρ (a*k.val*a⁻¹)).left (e.symm i) ≠ 1) = _
    have hconj : (ρ (a*k.val*a⁻¹)).left (e.symm i) =
        (ρ a).left (e.symm i) * (ρ k.val).left (e.symm (g i)) * ((ρ a).left (e.symm i))⁻¹ := by
      simp only [map_mul,map_inv,conj_eq_inl (ρ a) (hright k),SemidirectProduct.left_inl,hg']
    change decide ((ρ (a*k.val*a⁻¹)).left (e.symm i) ≠ 1) = decide ((ρ k.val).left (e.symm (g i)) ≠ 1)
    rw [hconj]
    simp only [mul_inv_eq_one, mul_eq_left, decide_not]
  intro hcard
  have hk : ∃ k, row k ≠ (fun _ => false) ∧ row k ≠ (fun _ => true) := by
    by_contra! h
    have hi : Function.Injective (fun k : K => row k 0) := by
      intro a b hab
      apply hinj
      by_cases ha : row a = (fun _ => false) <;> by_cases hb : row b = (fun _ => false)
      · exact ha.trans hb.symm
      · simp [ha,h b hb] at hab
      · simp [h a ha,hb] at hab
      · exact (h a ha).trans (h b hb).symm
    have hh := Nat.card_le_card_of_injective _ hi
    change Nat.card (MulAction.toPermHom U (blockSystem U B)).ker ≤ Nat.card Bool at hh
    rw [hcard] at hh
    norm_num [Nat.card_eq_fintype_card] at hh
  obtain ⟨k,hk₀,hk₁⟩ := hk
  let S := bitOrbit (row k)
  let zeroRow : BitRow := fun _ => false
  have h0 : zeroRow ∉ S := by
    rintro hz
    change zeroRow ∈ bitOrbit (row k) at hz
    unfold bitOrbit at hz
    obtain ⟨g,_,he⟩ := Finset.mem_image.mp hz
    apply hk₀
    funext i
    simpa [zeroRow] using congrFun he (g.symm i)
  have hle : insert zeroRow S ⊆ Finset.univ.image row := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,hzero⟩
    change r ∈ bitOrbit (row k) at hr
    unfold bitOrbit at hr
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨l,hl⟩ := hstable k g (Finset.mem_filter.mp hg).2
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl⟩
  have hh := Finset.card_le_card hle
  rw [Finset.card_insert_of_notMem h0,Finset.card_image_of_injective _ hinj,
    Finset.card_univ,Fintype.card_eq_nat_card] at hh
  have hbig := nonconstant_bitOrbit (row k) hk₀ hk₁
  change Nat.card K = 4 at hcard
  dsimp only [S] at hh
  omega

end Erdos1162

/-- info: 'Erdos1162.four_pair_kernel_card_ne_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.four_pair_kernel_card_ne_four
