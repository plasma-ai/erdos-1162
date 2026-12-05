module

public import Erdos1162.FiveWreathRank
import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Rank of permutation 5-groups

The transitive case uses the iterated regular wreath product in a Sylow subgroup.
The general case splits a proper orbit from its complement.
-/

public section

open Equiv

namespace Erdos1162

private theorem five_transitive_action_rank_le
    (G X : Type) [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPretransitive G X] [Nonempty X] (hG : IsPGroup 5 G) :
    100 * Group.rank G ≤ 21 * Nat.card X := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ := MulAction.toPermHom G X
  have hφ : Function.Injective φ := MulAction.toPerm_injective
  have hp : IsPGroup 5 φ.range := hG.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  let i : G →* ↥(P : Subgroup (Perm X)) :=
    φ.codRestrict _ (fun g => hP ⟨g, rfl⟩)
  have hi : Function.Injective i := fun _ _ he => hφ (congrArg Subtype.val he)
  obtain ⟨r, hr⟩ := hG.card_orbit (Classical.choice (inferInstance : Nonempty X))
  rw [MulAction.orbit_eq_univ, Nat.card_univ] at hr
  let C := Multiplicative (ZMod 5)
  have hC : Nat.card C = 5 := by
    change Nat.card (Multiplicative (ZMod 5)) = 5
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e := Sylow.mulEquivIteratedWreathProduct 5 r X hr C hC P
  let f := e.toMonoidHom.comp i
  have hf : Function.Injective f := e.injective.comp hi
  rw [Group.rank_congr (MonoidHom.ofInjective hf), hr]
  exact rank_iterated_wreath_five_le r f.range

/-- Every finite, faithful permutation 5-group has rank at most 21 percent of
its permutation degree. -/
theorem five_permutation_rank_le
    (G X : Type) [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (hG : IsPGroup 5 G) : 100 * Group.rank G ≤ 21 * Nat.card X := by
  classical
  have hmain : ∀ n : ℕ, ∀ (A Y : Type) [Group A] [Finite A] [Finite Y]
      [MulAction A Y] [FaithfulSMul A Y], Nat.card Y = n → IsPGroup 5 A →
        100 * Group.rank A ≤ 21 * Nat.card Y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A Y _ _ _ _ _ hdegree hA
      rcases subsingleton_or_nontrivial Y with hY | hY
      · let : Subsingleton A :=
          ⟨fun a b => eq_of_smul_eq_smul (α := Y) fun y => hY.elim _ _⟩
        rw [Group.rank_eq_zero, mul_zero]
        exact Nat.zero_le _
      · let : Nontrivial Y := hY
        by_cases ht : MulAction.IsPretransitive A Y
        · let : MulAction.IsPretransitive A Y := ht
          exact five_transitive_action_rank_le A Y hA
        · have hxy : ∃ x y : Y, ¬ ∃ g : A, g • x = y := by
            obtain ⟨x⟩ := (inferInstance : Nonempty Y)
            have hx : MulAction.orbit A x ≠ Set.univ := by
              intro h
              apply ht
              constructor
              intro a b
              have ha : a ∈ MulAction.orbit A x := h.symm ▸ Set.mem_univ a
              apply MulAction.mem_orbit_iff.mp
              rw [MulAction.orbit_eq_iff.mpr ha, h]
              exact Set.mem_univ b
            obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).mp hx
            exact ⟨x, y, fun h => hy (MulAction.mem_orbit_iff.mpr h)⟩
          obtain ⟨x, y, hxy⟩ := hxy
          let S : SubMulAction A Y :=
            { carrier := MulAction.orbit A x
              smul_mem' g _ hz := MulAction.mem_orbit_of_mem_orbit g hz }
          have hx : x ∈ S := MulAction.mem_orbit_self x
          have hy : y ∉ S := fun h => hxy (MulAction.mem_orbit_iff.mp h)
          let f : A →* Perm S := MulAction.toPermHom A S
          let : FaithfulSMul f.ker ↥(Sᶜ) := by
            refine ⟨?_⟩
            intro a b h
            apply Subtype.ext
            apply eq_of_smul_eq_smul (α := Y)
            intro z
            by_cases hz : z ∈ S
            · have fixes (k : f.ker) : (k : A) • z = z :=
                congrArg Subtype.val
                  (Equiv.congr_fun (show f k.val = 1 from k.property) ⟨z, hz⟩)
              exact (fixes a).trans (fixes b).symm
            · exact congrArg (fun t : ↥(Sᶜ) => (t : Y)) (h ⟨z, hz⟩)
          have hSlt : Nat.card S < n := by
            rw [← hdegree]
            exact Finite.card_subtype_lt (p := fun z : Y => z ∈ S) hy
          have hClt : Nat.card ↥(Sᶜ) < n := by
            rw [← hdegree]
            exact Finite.card_subtype_lt (p := fun z : Y => z ∈ Sᶜ) (x := x) (fun h => h hx)
          have hsplit : Nat.card S + Nat.card ↥(Sᶜ) = Nat.card Y := by
            change Nat.card S + Nat.card {z : Y // z ∉ S} = Nat.card Y
            simpa only [Nat.card_sum] using
              Nat.card_congr (Equiv.sumCompl (fun z : Y => z ∈ S))
          have hP : IsPGroup 5 f.range :=
            hA.of_surjective f.rangeRestrict f.rangeRestrict_surjective
          have hI := ih (Nat.card S) hSlt f.range S rfl hP
          have hK := ih (Nat.card ↥(Sᶜ)) hClt f.ker ↥(Sᶜ) rfl (hA.to_subgroup f.ker)
          calc
            100 * Group.rank A ≤ 100 * (Group.rank f.ker + Group.rank f.range) :=
              Nat.mul_le_mul_left 100 (rank_le_rank_ker_add_rank_range f)
            _ = 100 * Group.rank f.ker + 100 * Group.rank f.range := Nat.mul_add ..
            _ ≤ 21 * Nat.card ↥(Sᶜ) + 21 * Nat.card S := Nat.add_le_add hK hI
            _ = 21 * Nat.card Y := by
              rw [← Nat.mul_add, Nat.add_comm (Nat.card ↥(Sᶜ)), hsplit]
  exact hmain (Nat.card X) G X rfl hG

private abbrev C5 := Multiplicative (ZMod 5)

private theorem card_cyclic_five : Nat.card C5 = 5 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5)

private theorem restrict_sylow_five_injective {G : Type} [Group G] [Finite G]
    (P : Sylow 5 G) :
    Function.Injective (fun f : G →* C5 => f.comp P.toSubgroup.subtype) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro f g h
  let d := f * g⁻¹
  have hP : P.toSubgroup ≤ d.ker := by
    intro x hx
    have he := DFunLike.congr_fun h ⟨x, hx⟩
    change f x = g x at he
    change f x * (g x)⁻¹ = 1
    rw [he, mul_inv_cancel]
  have hdiv : d.ker.index ∣ 5^1 := by
    rw [Subgroup.index_ker]
    simpa only [card_cyclic_five, pow_one] using d.range.card_subgroup_dvd_card
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hdiv
  have htop : d.ker = ⊤ := by
    apply Subgroup.index_eq_one.mp
    cases i with
    | zero => simpa using hi
    | succ i =>
      exact False.elim (P.not_dvd_index ((dvd_pow_self 5 (Nat.succ_ne_zero i)).trans
        (hi ▸ Subgroup.index_dvd_of_le hP)))
  ext x
  have he : x ∈ d.ker := htop ▸ Subgroup.mem_top x
  change f x * (g x)⁻¹ = 1 at he
  exact (mul_inv_eq_one (G := C5)).mp he

/-- Cyclic-five characters of a permutation subgroup are determined by at
most `⌊21 b / 100⌋` generators of its 5-Sylow subgroup. -/
theorem card_perm_hom_cyclic_five_le (b : ℕ) (J : Subgroup (Perm (Fin b))) :
    Nat.card (J →* Multiplicative (ZMod 5)) ≤ 5^(21*b/100) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 J := Classical.choice inferInstance
  let : Finite (J →* C5) :=
    Finite.of_injective (fun f : J →* C5 => (f : J → C5)) DFunLike.coe_injective
  let : Finite (↥P →* C5) :=
    Finite.of_injective (fun f : ↥P →* C5 => (f : ↥P → C5)) DFunLike.coe_injective
  have hr : Group.rank (↥P) ≤ 21*b/100 := by
    have h := five_permutation_rank_le (↥P) (Fin b) P.isPGroup'
    rw [Nat.card_fin] at h
    omega
  obtain ⟨S, hcard, hgen⟩ := Group.rank_spec (↥P)
  let restrict (f : ↥P →* C5) (x : S) := f x
  have hi : Function.Injective restrict := by
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hgen (fun x hx => congrFun h ⟨x, hx⟩)
  calc
    _ ≤ Nat.card (↥P →* C5) := Nat.card_le_card_of_injective _
      (restrict_sylow_five_injective P)
    _ ≤ Nat.card (S → C5) := Nat.card_le_card_of_injective restrict hi
    _ = 5^Group.rank (↥P) := by
      rw [Nat.card_fun, card_cyclic_five, Nat.card_eq_fintype_card (α := ↥S),
        Fintype.card_coe, hcard]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hr

end Erdos1162
