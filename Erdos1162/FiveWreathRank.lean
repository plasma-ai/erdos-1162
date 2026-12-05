module

public import Erdos1162.PrimeRankExtension
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.NormNum

/-!
# Rank of subgroups of iterated cyclic-five wreath products

If every subgroup of a finite group `D` has rank at most `k`, then every subgroup of `D ≀ C_5` has
rank at most `5k + 1`. Starting from explicit bounds at depths zero, one and two,
`rank_iterated_wreath_five_le` shows that every subgroup `H` of the `r`-fold iterated wreath product
of `ZMod 5` satisfies `100·rank H ≤ 21·5^r`, so its rank is at most 21 percent of the permutation
degree.
-/

@[expose] public section

open Equiv

namespace Erdos1162

private abbrev C5 := Multiplicative (ZMod 5)

private theorem card_cyclic_five : Nat.card C5 = 5 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5)

private theorem rank_le_finite_product_of_injective
    {D : Type*} [Group D] [Finite D] (k : ℕ)
    (hD : ∀ H : Subgroup D, Group.rank H ≤ k)
    (n : ℕ) {G : Type*} [Group G] [Finite G]
    (e : G →* (Fin n → D)) (he : Function.Injective e) :
    Group.rank G ≤ n*k := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := ⟨fun _ _ => he (funext fun i => Fin.elim0 i)⟩
    rw [Group.rank_eq_zero G, Nat.zero_mul]
  | succ n ih =>
    let p : G →* D := (Pi.evalMonoidHom _ 0).comp e
    let i : p.ker →* (Fin n → D) :=
      MonoidHom.pi (fun j => (Pi.evalMonoidHom _ j.succ).comp (e.comp p.ker.subtype))
    have hi : Function.Injective i := by
      intro a b h
      apply Subtype.ext
      apply he
      funext j
      refine Fin.cases ?_ (fun j => congrFun h j) j
      exact (show p a.val = 1 from a.property).trans
        (show p b.val = 1 from b.property).symm
    exact (rank_le_rank_ker_add_rank_range p).trans (by
      have hk := ih i hi
      have hr := hD p.range
      rw [Nat.succ_mul]
      omega)

private theorem wreath_right_kernel_rank_le {D : Type*} [Group D] [Finite D]
    (H : Subgroup (D ≀ᵣ C5)) (k : ℕ) (hD : ∀ T : Subgroup D, Group.rank T ≤ k) :
    Group.rank (((RegularWreathProduct.rightHom (D := D) (Q := C5)).comp H.subtype).ker) ≤ 5*k := by
  classical
  let p : H →* C5 := RegularWreathProduct.rightHom.comp H.subtype
  let f : C5 ≃ Fin 5 := Finite.equivFinOfCardEq card_cyclic_five
  let e : p.ker →* (Fin 5 → D) :=
    { toFun := fun u j => u.val.val.left (f.symm j)
      map_one' := rfl
      map_mul' := fun u v => by
        funext j
        change (u.val.val * v.val.val).left (f.symm j) =
          u.val.val.left (f.symm j) * v.val.val.left (f.symm j)
        rw [RegularWreathProduct.mul_left]
        have hu : u.val.val.right = 1 := u.property
        simp [hu] }
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext x
      have hx := congrFun h (f x)
      simpa only [e, MonoidHom.coe_mk, OneHom.coe_mk, f.symm_apply_apply] using hx
    · exact (show a.val.val.right = 1 from a.property).trans
        (show b.val.val.right = 1 from b.property).symm
  exact rank_le_finite_product_of_injective k hD 5 e he

private theorem rank_wreath_le {D : Type*} [Group D] [Finite D]
    (H : Subgroup (D ≀ᵣ C5)) (k : ℕ) (hD : ∀ T : Subgroup D, Group.rank T ≤ k) :
    Group.rank H ≤ 5*k+1 := by
  let p : H →* C5 := RegularWreathProduct.rightHom.comp H.subtype
  have hd : Nat.card p.range ∣ 5^1 := by
    simpa only [card_cyclic_five, pow_one] using p.range.card_subgroup_dvd_card
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
  exact (rank_le_rank_ker_add_rank_range p).trans
    (Nat.add_le_add (wreath_right_kernel_rank_le H k hD)
      ((rank_le_exponent_of_prime_power_card Nat.prime_five hc).trans hi))

private theorem rank_iterated_wreath_zero (H : Subgroup (IteratedWreathProduct C5 0)) :
    Group.rank H = 0 := by
  have : Subsingleton H := ⟨fun a b => Subtype.ext
    (Subsingleton.elim (α := PUnit) a.val b.val)⟩
  exact Group.rank_eq_zero H

private theorem rank_iterated_wreath_one (H : Subgroup (IteratedWreathProduct C5 1)) :
    Group.rank H ≤ 1 := by
  have hc : Nat.card (IteratedWreathProduct C5 1) = 5 := by
    rw [IteratedWreathProduct.card, card_cyclic_five]
    norm_num
  have hd : Nat.card H ∣ 5^1 := by
    simpa only [hc, pow_one] using H.card_subgroup_dvd_card
  obtain ⟨i, hi, hH⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
  exact (rank_le_exponent_of_prime_power_card Nat.prime_five hH).trans hi

private theorem exists_not_fifth_power_one :
    ∃ g : IteratedWreathProduct C5 2, g^5 ≠ 1 := by
  change ∃ g : (PUnit ≀ᵣ C5) ≀ᵣ C5, g^5 ≠ 1
  let z : C5 := Multiplicative.ofAdd (1 : ZMod 5)
  let a : PUnit ≀ᵣ C5 := ⟨1, z⟩
  let g : (PUnit ≀ᵣ C5) ≀ᵣ C5 := ⟨fun q => if q = 1 then a else 1, z⟩
  refine ⟨g, ?_⟩
  have h : ((g^5).left 1).right ≠ (1 : C5) := by decide
  exact fun he => h (congrArg (fun u : (PUnit ≀ᵣ C5) ≀ᵣ C5 => (u.left 1).right) he)

private theorem rank_iterated_wreath_two (H : Subgroup (IteratedWreathProduct C5 2)) :
    Group.rank H ≤ 5 := by
  let W := IteratedWreathProduct C5 2
  have hw : Nat.card W = 5^6 := by
    dsimp only [W]
    rw [IteratedWreathProduct.card, card_cyclic_five]
    norm_num [Finset.sum_range_succ]
  obtain ⟨i, hi, hH⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp
    (hw ▸ H.card_subgroup_dvd_card : Nat.card H ∣ 5^6)
  by_cases hmax : i = 6
  · have htop : H = ⊤ := (Subgroup.card_eq_iff_eq_top H).mp (by rw [hH, hw, hmax])
    rw [htop, Group.rank_congr (Subgroup.topEquiv (G := W))]
    change Group.rank (IteratedWreathProduct C5 2) ≤ 5
    obtain ⟨g, hg⟩ := exists_not_fifth_power_one
    let K := Subgroup.zpowers g
    obtain ⟨a, ha, hk⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp
      (hw ▸ K.card_subgroup_dvd_card : Nat.card K ∣ 5^6)
    have ha' : 2 ≤ a := by
      by_contra! he
      have hdivide : orderOf g ∣ 5 := by
        rw [← Nat.card_zpowers g, hk, ← pow_one 5]
        exact pow_dvd_pow _ (by omega)
      exact hg (orderOf_dvd_iff_pow_eq_one.mp hdivide)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp
      (hw ▸ K.index_dvd_card : K.index ∣ 5^6)
    have hj' : a+j = 6 := by
      apply (Nat.pow_right_injective (by decide : 1 < 5))
      change 5^(a+j) = 5^6
      rw [pow_add, ← hk, ← hj, K.card_mul_index, hw]
    have hK : Group.rank K ≤ 1 := by
      obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic K)
      apply (Group.rank_le (S := {x}) ?_).trans (Finset.card_singleton x).le
      simpa only [Finset.coe_singleton, Subgroup.zpowers_eq_closure] using hx
    have h := rank_le_rank_add_index_factors K
    rw [hj, Nat.prime_five.primeFactorsList_pow, List.length_replicate] at h
    omega
  · exact (rank_le_exponent_of_prime_power_card Nat.prime_five hH).trans (by omega)

private theorem rank_iterated_wreath_five_aux (n : ℕ)
    (H : Subgroup (IteratedWreathProduct C5 (n+2))) :
    4*Group.rank H+1 ≤ 21*5^n := by
  induction n with
  | zero =>
    have h : Group.rank H ≤ 5 := rank_iterated_wreath_two H
    rw [pow_zero, mul_one]
    omega
  | succ n ih =>
    let k := (21*5^n-1)/4
    have hk (T : Subgroup (IteratedWreathProduct C5 (n+2))) : Group.rank T ≤ k := by
      have h : 4*Group.rank T+1 ≤ 21*5^n := ih T
      dsimp only [k]
      omega
    have hstep : Group.rank H ≤ 5*k+1 := rank_wreath_le H k hk
    have hm : 1 ≤ 21*5^n := Nat.succ_le_of_lt (by positivity)
    have hk' : 4*k+1 ≤ 21*5^n := by
      have h := Nat.div_mul_le_self (21*5^n-1) 4
      dsimp only [k]
      omega
    rw [pow_succ]
    omega

/-- A subgroup of an iterated cyclic-five wreath product has rank at most
21 percent of the natural permutation degree. -/
theorem rank_iterated_wreath_five_le (r : ℕ)
    (H : Subgroup (IteratedWreathProduct (Multiplicative (ZMod 5)) r)) :
    100*Group.rank H ≤ 21*5^r := by
  match r with
  | 0 =>
    have h : Group.rank H = 0 := rank_iterated_wreath_zero H
    rw [h, mul_zero]
    exact Nat.zero_le _
  | 1 =>
    have h : Group.rank H ≤ 1 := rank_iterated_wreath_one H
    rw [pow_one]
    omega
  | n+2 =>
    have h : 4*Group.rank H+1 ≤ 21*5^n := rank_iterated_wreath_five_aux n H
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega

end Erdos1162
