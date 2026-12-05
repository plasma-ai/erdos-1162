module

public import Erdos1162.MinimalBlock
public import Erdos1162.ImprimitiveEmbedding
import Mathlib.Data.Finite.Perm

/-!
# Order of the flip kernel on four pairs

For a transitive eight-point group `U`, let `B` be a minimal block of size two with four translates.
The kernel of the action on these translates embeds in the product of their four permutation groups,
so its order divides 16 (`four_pair_top_kernel_card_dvd`).
-/

public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- The actual flip kernel embeds in the sixteen independent choices of a
permutation on each of four pairs. -/
theorem four_pair_top_kernel_card_dvd (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B)
    (hf : Nat.card B = 2) (hs : Nat.card (blockSystem U B) = 4) :
    Nat.card (MulAction.toPermHom U (blockSystem U B)).ker ∣ 16 := by
  let K := (MulAction.toPermHom U (blockSystem U B)).ker
  obtain ⟨t⟩ : Nonempty (Transversal U hB.canonicalLabelling.baseLabel) := inferInstance
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding t
  have hright (g : K) : (ρ g.val).right = 1 :=
    Subtype.ext (MonoidHom.mem_ker.mp g.property)
  let f : K →* (blockSystem U B → inducedGroup (stabilizer U B) B) := {
    toFun := fun g => (ρ g.val).left
    map_one' := by change (ρ 1).left = 1; rw [map_one]; rfl
    map_mul' := fun x y => by
      funext j
      change (ρ (x.val*y.val)).left j = (ρ x.val).left j * (ρ y.val).left j
      rw [map_mul,WreathProduct.mul_left_apply,hright]
      simp }
  have hi : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective t
    exact SemidirectProduct.ext he ((hright g).trans (hright h).symm)
  have hd := Subgroup.card_dvd_of_injective f hi
  rw [Nat.card_fun,hs] at hd
  have hc : Nat.card (inducedGroup (stabilizer U B) B) ∣ 2 := by
    simpa only [Nat.card_perm,hf,Nat.factorial_two] using
      (inducedGroup (stabilizer U B) B).card_subgroup_dvd_card
  exact hd.trans (pow_dvd_pow_of_dvd hc 4)

end Erdos1162

/-- info: 'Erdos1162.four_pair_top_kernel_card_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.four_pair_top_kernel_card_dvd
