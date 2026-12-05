module

public import Erdos1162.LabelledProfiles
public import Erdos1162.DegreeTransport
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-!
# Matchings for subgroups with orbits of size at most two

`HasOnlyPairOrbits H` says that every orbit of `H ≤ S_n` has one or two points. Such a subgroup is
abelian (`isMulCommutative_of_hasOnlyPairOrbits`) and preserves each pair and fixed point of a
matching with `⌊n/2⌋` pairs (`exists_full_pair_matching`), and the subgroups preserving a fixed
matching inject into the subspaces of `F₂^⌊n/2⌋`. `pairOrbitSubgroupCount_le` bounds the number of
such subgroups by the number of matching layouts times the number of these subspaces.
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Every orbit of this subgroup is a singleton or a pair. -/
def HasOnlyPairOrbits {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, Nat.card (MulAction.orbit H x) ≤ 2

/-- Every element independently preserves each pair and fixed point of the matching. -/
def PreservesMatching {n : ℕ} (σ : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ (h : H) (x : Fin n), h.val x = x ∨ h.val x = σ x

private theorem exists_involution_cover {n : ℕ} {H : Subgroup (Perm (Fin n))} (hH : HasOnlyPairOrbits H) :
    ∃ σ : Perm (Fin n), σ ^ 2 = 1 ∧ PreservesMatching σ H := by
  classical
  let P (x y : Fin n) := y ∈ MulAction.orbit H x ∧ y ≠ x
  have uniq {x y z} (hy : P x y) (hz : P x z) : y = z := by
    by_contra h
    have hlt := (Set.two_lt_ncard_iff (s := MulAction.orbit H x)).mpr
      ⟨x, y, z, MulAction.mem_orbit_self _, hy.1, hz.1, hy.2.symm, hz.2.symm, h⟩
    exact (not_lt_of_ge (hH x)) hlt
  let f (x : Fin n) := if h : ∃ y, P x y then Classical.choose h else x
  have hf {x y} (hy : P x y) : f x = y := by
    have h : ∃ z, P x z := ⟨y, hy⟩
    exact (dif_pos h).trans (uniq (Classical.choose_spec h) hy)
  have hinv : Function.Involutive f := by
    intro x
    by_cases he : ∃ y, P x y
    · obtain ⟨y, hy⟩ := he
      rw [hf hy]
      exact hf ⟨MulAction.mem_orbit_symm.mp hy.1, hy.2.symm⟩
    · simp [f, he]
  refine ⟨hinv.toPerm f, ?_, ?_⟩
  · exact Equiv.ext fun x => hinv x
  · intro h x
    by_cases hx : h.val x = x
    · exact Or.inl hx
    · exact Or.inr (hf ⟨⟨h, rfl⟩, hx⟩).symm

/-- Any subgroup with orbits of size at most two preserves a matching of maximum size. -/
theorem exists_full_pair_matching {n : ℕ} {H : Subgroup (Perm (Fin n))} (hH : HasOnlyPairOrbits H) :
    ∃ σ : Perm (Fin n), σ.cycleType = Multiset.replicate (n / 2) 2 ∧ PreservesMatching σ H := by
  classical
  let A := {σ : Perm (Fin n) // σ ^ 2 = 1 ∧ PreservesMatching σ H}
  obtain ⟨σ, hs⟩ := exists_involution_cover hH
  let : Nonempty A := ⟨⟨σ, hs⟩⟩
  obtain ⟨g, hmax⟩ := Finite.exists_max (fun a : A => a.val.support.card)
  have hfix : (Function.fixedPoints g.val).ncard ≤ 1 := by
    by_contra! hlt
    obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (s := Function.fixedPoints g.val)).mp hlt
    change g.val x = x at hx
    change g.val y = y at hy
    have hd : g.val.Disjoint (swap x y) := by
      intro z
      by_cases hz : z = x ∨ z = y
      · rcases hz with rfl | rfl <;> exact Or.inl (by assumption)
      · exact Or.inr (swap_apply_of_ne_of_ne (fun h => hz (.inl h)) (fun h => hz (.inr h)))
    let q := g.val * swap x y
    have hq : q ^ 2 = 1 := calc
      _ = g.val ^ 2 * (swap x y) ^ 2 := hd.commute.mul_pow 2
      _ = _ := by rw [g.property.1]; simp [pow_two]
    have hc : PreservesMatching q H := by
      intro h z
      rcases g.property.2 h z with hh | hh
      · exact Or.inl hh
      · by_cases hz : z = x ∨ z = y
        · rcases hz with rfl | rfl
          · exact Or.inl (hh.trans hx)
          · exact Or.inl (hh.trans hy)
        · exact Or.inr (by simpa [q, Perm.mul_apply,
              swap_apply_of_ne_of_ne (fun h => hz (.inl h)) (fun h => hz (.inr h))] using hh)
    have hb := hmax ⟨q, hq, hc⟩
    change q.support.card ≤ g.val.support.card at hb
    rw [show q.support = _ from hd.support_mul, Finset.card_union_of_disjoint hd.disjoint_support,
      Perm.card_support_swap hxy] at hb
    omega
  have htype : g.val.cycleType = Multiset.replicate g.val.cycleType.card 2 :=
    Perm.cycleType_of_pow_prime_eq_one g.property.1
  have hsupp := g.val.sum_cycleType_le
  have hfcount := g.val.card_fixedPoints
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hfcount] at hfix
  nth_rw 1 [htype] at hfix hsupp
  simp only [Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hfix hsupp
  exact ⟨g.val, htype.trans (by congr 1; omega), g.property.2⟩

private abbrev LeftEnd {n : ℕ} (σ : Perm (Fin n)) := {x : Fin n // x < σ x}

private theorem card_leftEnd {n : ℕ} (σ : Perm (Fin n)) (hi : Function.Involutive σ)
    (hc : σ.cycleType = Multiset.replicate (n / 2) 2) : Nat.card (LeftEnd σ) = n / 2 := by
  classical
  let e : LeftEnd σ ⊕ LeftEnd σ ≃ ↥σ.support :=
    { toFun := fun z => match z with
        | .inl x => ⟨x.val, Perm.mem_support.mpr x.property.ne'⟩
        | .inr x => ⟨σ x.val, Perm.mem_support.mpr (by rw [hi]; exact x.property.ne)⟩
      invFun := fun x => if h : x.val < σ x.val then .inl ⟨x.val, h⟩ else
        .inr ⟨σ x.val, by rw [hi]; exact lt_of_le_of_ne (le_of_not_gt h) (Perm.mem_support.mp x.property)⟩
      left_inv := by
        rintro (x | x)
        · simp [x.property]
        · have hn : ¬σ x.val < σ (σ x.val) := by rw [hi x.val]; exact x.property.not_gt
          dsimp only
          rw [dif_neg hn]
          exact congrArg Sum.inr (Subtype.ext (hi x.val))
      right_inv := by
        intro x
        dsimp only
        split_ifs
        · rfl
        · exact Subtype.ext (hi _) }
  have hh := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥σ.support), Fintype.card_coe,
    ← σ.sum_cycleType, hc, Multiset.sum_replicate, smul_eq_mul] at hh
  omega

/-- The full group of independent flips on one fixed matching. -/
private def pairFlips {n : ℕ} (σ : Perm (Fin n)) (hi : Function.Involutive σ) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ x, g x = x ∨ g x = σ x}
  one_mem' := fun _ => .inl rfl
  mul_mem' := by
    intro a b ha hb x
    change a (b x) = x ∨ a (b x) = σ x
    apply pair_eq_iff.mp
    calc
      _ = {b x, σ (b x)} := pair_eq_iff.mpr (ha (b x))
      _ = _ := pair_eq_iff.mpr (hb x)
  inv_mem' := by
    intro a ha x
    apply pair_eq_iff.mp
    have h := (pair_eq_iff.mpr (ha (a⁻¹ x))).symm
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at h
    exact h
where
  pair_eq_iff {x y : Fin n} : ({y, σ y} : Set (Fin n)) = {x, σ x} ↔ y = x ∨ y = σ x := by
    constructor
    · intro h
      have hy : y ∈ ({y, σ y} : Set (Fin n)) := Set.mem_insert _ _
      rw [h] at hy
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy
    · rintro (rfl | rfl)
      · rfl
      · rw [hi]
        exact Set.pair_comm _ _

private theorem flip_commutes {n : ℕ} {σ : Perm (Fin n)} {hi : Function.Involutive σ}
    (h : pairFlips σ hi) (x : Fin n) : h.val (σ x) = σ (h.val x) := by
  rcases h.property x with hx | hx <;> rw [hx]
  · rcases h.property (σ x) with hh | hh
    · exact hh
    · rw [hi] at hh
      exact hh.trans (h.val.injective (hh.trans hx.symm)).symm
  · rw [hi]
    rcases h.property (σ x) with hh | hh
    · exact hh.trans (h.val.injective (hh.trans hx.symm))
    · exact hh.trans (hi x)

/-- A flip is determined by its indicator at the smaller end of each matched pair. -/
private noncomputable def pairFlipVector {n : ℕ} (σ : Perm (Fin n)) (hi : Function.Involutive σ) :
    pairFlips σ hi →* Multiplicative (LeftEnd σ → ZMod 2) where
  toFun a := Multiplicative.ofAdd fun x => if a.val x.val = x.val then 0 else 1
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext x
    simp
  map_mul' a b := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext x
    change (if a.val (b.val x.val) = x.val then 0 else 1) =
      (if a.val x.val = x.val then 0 else 1) + (if b.val x.val = x.val then 0 else 1 : ZMod 2)
    by_cases hb : b.val x.val = x.val
    · simp only [hb, if_pos, add_zero]
    · have hb' := (b.property x.val).resolve_left hb
      rw [hb', flip_commutes a, if_neg x.property.ne']
      by_cases ha : a.val x.val = x.val
      · simp [ha, x.property.ne']
      · rw [(a.property x.val).resolve_left ha, hi, if_pos rfl, if_neg x.property.ne']
        decide

private theorem pairFlipVector_injective {n : ℕ} (σ : Perm (Fin n)) (hi : Function.Involutive σ) :
    Function.Injective (pairFlipVector σ hi) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a h
  have hleft (x : Fin n) (hx : x < σ x) : a.val x = x := by
    have hh := congrArg (fun z : Multiplicative (LeftEnd σ → ZMod 2) => z.toAdd ⟨x, hx⟩) h
    change (if a.val x = x then 0 else 1 : ZMod 2) = 0 at hh
    by_contra hn
    simp [hn] at hh
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change a.val x = x
  rcases lt_trichotomy x (σ x) with hx | hx | hx
  · exact hleft x hx
  · simpa only [← hx, or_self] using a.property x
  · have hh := hleft (σ x) (by rw [hi]; exact hx)
    rw [flip_commutes] at hh
    exact σ.injective hh

/-- A subgroup acting on singleton and two-point orbits is abelian. -/
theorem isMulCommutative_of_hasOnlyPairOrbits {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (hH : HasOnlyPairOrbits H) : IsMulCommutative H := by
  obtain ⟨σ, hs, h⟩ := exists_involution_cover hH
  have hi : Function.Involutive σ := fun x => DFunLike.congr_fun hs x
  have hle : H ≤ pairFlips σ hi := fun x hx => h ⟨x, hx⟩
  let f := (pairFlipVector σ hi).comp (Subgroup.inclusion hle)
  apply IsMulCommutative.of_comm
  intro a b
  apply (pairFlipVector_injective σ hi).comp (Subgroup.inclusion_injective hle)
  change f (a * b) = f (b * a)
  simp only [map_mul]
  exact mul_comm _ _

/-- The subgroups preserving a given maximum matching inject into the binary subspaces on its pairs. -/
theorem card_subgroups_preserving_matching_le {n : ℕ} (σ : Perm (Fin n))
    (hc : σ.cycleType = Multiset.replicate (n / 2) 2) :
    Nat.card {H : Subgroup (Perm (Fin n)) // PreservesMatching σ H} ≤
      Nat.card (Submodule (ZMod 2) (Fin (n / 2) → ZMod 2)) := by
  classical
  have hσ : σ ^ 2 = 1 := (Perm.pow_prime_eq_one_iff (p := 2)).mpr fun c hc' =>
    Multiset.eq_of_mem_replicate (hc ▸ hc')
  have hi : Function.Involutive σ := fun x => DFunLike.congr_fun hσ x
  let A := {H : Subgroup (Perm (Fin n)) // PreservesMatching σ H}
  let f (H : A) : Subgroup (pairFlips σ hi) := H.val.subgroupOf _
  have hf (H : A) : (f H).map (pairFlips σ hi).subtype = H.val :=
    Subgroup.map_subgroupOf_eq_of_le (fun x hx => H.property ⟨x, hx⟩)
  have hfi : Function.Injective f := by
    intro H K h
    exact Subtype.ext ((hf H).symm.trans ((congrArg (Subgroup.map (pairFlips σ hi).subtype) h).trans (hf K)))
  let e : LeftEnd σ ≃ Fin (n / 2) := Finite.equivFinOfCardEq (card_leftEnd σ hi hc)
  let ev : (LeftEnd σ → ZMod 2) ≃ₗ[ZMod 2] (Fin (n / 2) → ZMod 2) :=
    LinearEquiv.funCongrLeft _ _ e.symm
  calc
    _ ≤ Nat.card (Subgroup (pairFlips σ hi)) := Nat.card_le_card_of_injective _ hfi
    _ ≤ Nat.card (Subgroup (Multiplicative (LeftEnd σ → ZMod 2))) :=
      Nat.card_le_card_of_injective _ (Subgroup.map_injective (f := pairFlipVector σ hi)
        (pairFlipVector_injective σ hi))
    _ = Nat.card (AddSubgroup (LeftEnd σ → ZMod 2)) := Nat.card_congr AddSubgroup.toSubgroup.toEquiv.symm
    _ = Nat.card (Submodule (ZMod 2) (LeftEnd σ → ZMod 2)) := Nat.card_congr (AddSubgroup.toZModSubmodule 2).toEquiv
    _ = _ := Nat.card_congr (Submodule.orderIsoMapComap ev).toEquiv

private abbrev Matching (n : ℕ) := {σ : Perm (Fin n) // σ.cycleType = Multiset.replicate (n / 2) 2}

private theorem card_matchings_mul (n : ℕ) :
    Nat.card (Matching n) * ((n / 2).factorial * 2 ^ (n / 2)) = n.factorial := by
  classical
  let R := n / 2
  have hle : R * 2 ≤ n := Nat.div_mul_le_self n _
  have hrem : (n - R * 2).factorial = 1 := by
    exact Nat.factorial_eq_one.mpr (by dsimp [R]; omega)
  have hmem : ∀ a ∈ Multiset.replicate R 2, 2 ≤ a := fun _ ha => (Multiset.eq_of_mem_replicate ha).ge
  have hsum : (Multiset.replicate R 2).sum ≤ Fintype.card (Fin n) := by simpa using hle
  have hh := Perm.card_of_cycleType_mul_eq (Fin n) (Multiset.replicate R 2)
  rw [if_pos ⟨hsum, hmem⟩] at hh
  have hprod : (∏ k ∈ (Multiset.replicate R 2).toFinset, ((Multiset.replicate R 2).count k).factorial) =
      R.factorial := by
    by_cases hzero : R = 0 <;> simp [Multiset.toFinset_replicate, hzero]
  simpa only [Matching, Nat.card_eq_fintype_card, Fintype.card_subtype, R, Multiset.sum_replicate,
    smul_eq_mul, Fintype.card_fin, Multiset.prod_replicate, hprod, hrem, one_mul,
    Nat.mul_comm (2 ^ R)] using hh

private theorem card_pair_layout_mul (R : ℕ) (ε : Bool) :
    Nat.card (ProfileLayout ε ((((0, 0), R), 0), false)) * (R.factorial * 2 ^ R) = (2 * R + ε.toNat).factorial := by
  have hd (i : Fin 6) : 0 < profileOrbitDegree i := by fin_cases i <;> decide
  have h := card_orbitLayout_mul (profileMultiplicity ε ((((0, 0), R), 0), false)) profileOrbitDegree profileOrbitNormalizer hd
  simp_rw [card_profileOrbitNormalizer] at h
  cases ε <;> simpa [ProfileLayout, profileMultiplicity, profileOrbitDegree,
    Fin.prod_univ_succ, Fin.sum_univ_succ, Nat.mul_comm R 2] using h

/-- A labelled subgroup with two-point or singleton orbits is specified by a maximal matching
and a binary subspace on its pairs. The same subgroup can admit several matchings. -/
theorem pairOrbitSubgroupCount_le (n : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin n)) // HasOnlyPairOrbits H} ≤
      Nat.card (ProfileLayout (decide (n % 2 = 1)) ((((0, 0), n / 2), 0), false)) *
        Nat.card (Submodule (ZMod 2) (Fin (n / 2) → ZMod 2)) := by
  classical
  let A := {H : Subgroup (Perm (Fin n)) // HasOnlyPairOrbits H}
  let F (σ : Matching n) := {H : Subgroup (Perm (Fin n)) // PreservesMatching σ.val H}
  let σ (H : A) : Matching n := ⟨(exists_full_pair_matching H.property).choose,
    (exists_full_pair_matching H.property).choose_spec.1⟩
  let f (H : A) : (τ : Matching n) × F τ :=
    ⟨σ H, H.val, (exists_full_pair_matching H.property).choose_spec.2⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z => z.2.1) h)
  have hmatch : Nat.card (Matching n) =
      Nat.card (ProfileLayout (decide (n % 2 = 1)) ((((0, 0), n / 2), 0), false)) := by
    have h := card_pair_layout_mul (n / 2) (decide (n % 2 = 1))
    rw [degree_from_rank_parity] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) ((card_matchings_mul n).trans h.symm)
  calc
    _ ≤ Nat.card ((τ : Matching n) × F τ) := Nat.card_le_card_of_injective f hf
    _ = ∑ τ : Matching n, Nat.card (F τ) := Nat.card_sigma
    _ ≤ ∑ _ : Matching n, Nat.card (Submodule (ZMod 2) (Fin (n / 2) → ZMod 2)) :=
      Finset.sum_le_sum (fun τ _ => card_subgroups_preserving_matching_le τ.val τ.property)
    _ = _ := by
      rw [← hmatch]
      simp [Nat.card_eq_fintype_card]

end Erdos1162
