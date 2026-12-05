module

public import Erdos1162.TransitiveGeneration
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Half-degree rank bound from block complements

Assuming `SmallerHalfDegreeBound n`, the rank inequality `2 · rank J ≤ n` holds in even primitive
degree `n ≥ 6` and, under size conditions, when a block complement is faithful on a suitable
subgroup or the single-block support has a small base. In a transitive three-block system it holds
for block size at least two with trivial single-block support. For block size at least five it also
holds if the support has a point with trivial stabilizer, or if the support is abelian and the block
component is primitive.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

/-- The McIver-Neumann induction hypothesis at all smaller permutation degrees. -/
def SmallerHalfDegreeBound (n : ℕ) : Prop :=
  ∀ m < n, ∀ K : Subgroup (Equiv.Perm (Fin m)), (m = 3 → K ≠ ⊤) → 2 * Group.rank K ≤ m

/-- The restriction of a block stabilizer to the complementary points. -/
def blockComplementPerm {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    stabilizer J B →* Equiv.Perm ↥Bᶜ where
  toFun g := g.val.val.subtypePerm (fun x => not_congr (mem_stabilizer_set.mp g.property x))
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem rank_bound_on_complement {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    (B : Set (Fin n)) (hB : B.Nonempty) (hthree : Bᶜ.ncard ≠ 3)
    (H : Subgroup J) (hH : H ≤ stabilizer J B)
    (hsupport : ∀ g : H, (∀ x ∉ B, g.val.val x = x) → g = 1)
    (ih : SmallerHalfDegreeBound n) : 2 * Group.rank H ≤ Bᶜ.ncard := by
  classical
  let f := (blockComplementPerm J B).comp (Subgroup.inclusion hH)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro g hg
    apply hsupport g
    intro x hx
    exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨x, hx⟩ : ↥Bᶜ))
  let e := Fintype.equivFin ↥Bᶜ
  let φ := e.permCongrHom.toMonoidHom.comp f
  have hφ : Function.Injective φ := e.permCongrHom.injective.comp hf
  have he : Fintype.card ↥Bᶜ = Bᶜ.ncard := (Nat.card_eq_fintype_card (α := ↥Bᶜ)).symm
  have htotal : B.ncard + Bᶜ.ncard = n := by simpa only [Nat.card_fin] using B.ncard_add_ncard_compl
  have hpos := (Set.ncard_pos B.toFinite).mpr hB
  have hsmall := ih _ (by omega : Fintype.card ↥Bᶜ < n) φ.range (fun h => (hthree (he ▸ h)).elim)
  rw [← Group.rank_congr (MonoidHom.ofInjective hφ), he] at hsmall
  exact hsmall

/-- A subgroup preserving a block can use the smaller degree of its complement
whenever the restriction is faithful. The block size pays for the index of the subgroup. -/
theorem half_degree_of_faithful_block_complement {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    (B : Set (Fin n)) (hB : B.Nonempty) (hthree : Bᶜ.ncard ≠ 3)
    (H : Subgroup J) (hH : H ≤ stabilizer J B)
    (hsupport : ∀ g : H, (∀ x ∉ B, g.val.val x = x) → g = 1)
    (hsize : 2 * H.index.primeFactorsList.length ≤ B.ncard)
    (ih : SmallerHalfDegreeBound n) :
    2 * Group.rank J ≤ n := by
  have hsmall := rank_bound_on_complement J B hB hthree H hH hsupport ih
  have htotal : B.ncard + Bᶜ.ncard = n := by simpa only [Nat.card_fin] using B.ncard_add_ncard_compl
  have hlarge := rank_le_rank_add_index_factors H
  omega

/-- For even primitive degree at least six, the smaller odd degree of a point
stabilizer leaves room for the one generator needed to extend it to the whole group. -/
theorem half_degree_of_even_primitive {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [IsPreprimitive J (Fin n)] (hn : 6 ≤ n) (heven : Even n) (ih : SmallerHalfDegreeBound n) :
    2 * Group.rank J ≤ n := by
  let x : Fin n := ⟨0, by omega⟩
  let B : Set (Fin n) := {x}
  have hcard : B.ncard = 1 := Set.ncard_singleton x
  have hsum : B.ncard + Bᶜ.ncard = n := by simpa only [Nat.card_fin] using B.ncard_add_ncard_compl
  have hH : stabilizer J x ≤ stabilizer J B := by rw [show B = {x} from rfl, stabilizer_singleton]
  have hsmall := rank_bound_on_complement J B ⟨x, rfl⟩ (by omega) (stabilizer J x) hH (by
    intro g hg
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro y
    by_cases h : y = x
    · subst y
      exact mem_stabilizer_iff.mp g.property
    · exact hg y h) ih
  let : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp
    (by simpa only [Nat.card_fin] using (show 1 < n by omega))
  have hlarge := rank_le_stabilizer_add_one_of_primitive (G := J) x
  obtain ⟨k, hk⟩ := heven
  omega

/-- A base for the permutations supported inside a block allows the same induction.
The number of possible ordered bases bounds the index of the pointwise stabilizer. -/
theorem half_degree_of_block_support_base {n d : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    (B : Set (Fin n)) (hblock : IsBlock J B) (hthree : Bᶜ.ncard ≠ 3)
    (u : Fin d → Fin n) (i₀ : Fin d) (hi : u i₀ ∈ B)
    (hbase : ∀ g : J, (∀ x ∉ B, g.val x = x) → (∀ i, g.val (u i) = u i) → g = 1)
    (hsize : 2 * Nat.log 2 (n ^ d) ≤ B.ncard)
    (ih : SmallerHalfDegreeBound n) :
    2 * Group.rank J ≤ n := by
  let H := stabilizer J u
  have hfixed (g : H) (i : Fin d) : g.val.val (u i) = u i :=
    congrFun (mem_stabilizer_iff.mp g.property) i
  have hH : H ≤ stabilizer J B := fun g hg =>
    hblock.stabilizer_le hi (mem_stabilizer_iff.mpr (hfixed ⟨g, hg⟩ i₀))
  apply half_degree_of_faithful_block_complement J B ⟨u i₀, hi⟩ hthree H hH _ _ ih
  · exact fun g hg => Subtype.ext (hbase g.val hg (hfixed g))
  · have hindex : H.index ≤ n ^ d := by
      rw [show H.index = (orbit J u).ncard from index_stabilizer J u]
      simpa only [Nat.card_fun, Nat.card_fin] using (orbit J u).ncard_le_card
    have h := (primeFactors_length_le_log H.index_ne_zero_of_finite).trans (Nat.log_mono_right hindex)
    omega

private theorem prime_factor_count {p : ℕ} (hp : p.Prime) : p.primeFactorsList.length = 1 := by
  simpa only [pow_one, List.length_replicate] using congrArg List.length (hp.primeFactorsList_pow 1)

/-- In a three-block system, one extra generator suffices even if the induced group
on the blocks is the full symmetric group. This applies whenever single-block support is trivial. -/
theorem half_degree_of_three_blocks_without_support {n : ℕ}
    (J : Subgroup (Equiv.Perm (Fin n))) [IsPretransitive J (Fin n)] (B : Set (Fin n))
    (hblock : IsBlock J B) (hthree : (orbit J B).ncard = 3) (hsize : 2 ≤ B.ncard)
    (hsupport : ∀ g : J, (∀ x ∉ B, g.val x = x) → g = 1)
    (ih : SmallerHalfDegreeBound n) :
    2 * Group.rank J ≤ n := by
  have hne : B.Nonempty := (Set.ncard_pos B.toFinite).mp (by omega)
  have hprod := hblock.ncard_block_mul_ncard_orbit_eq hne
  rw [hthree, Nat.card_fin] at hprod
  have htotal := B.ncard_add_ncard_compl
  rw [Nat.card_fin] at htotal
  apply half_degree_of_faithful_block_complement J B hne (by omega) (stabilizer J B) le_rfl _ _ ih
  · exact fun g hg => Subtype.ext (hsupport g.val hg)
  · simpa only [index_stabilizer, hthree, prime_factor_count Nat.prime_three, Nat.mul_one] using hsize

private theorem three_block_index_cost {r : ℕ} (hr : 5 ≤ r) :
    2 * (3 * r).primeFactorsList.length ≤ r := by
  have hr₀ : r ≠ 0 := by omega
  have hcount := (Nat.perm_primeFactorsList_mul (by decide : 3 ≠ 0) hr₀).length_eq
  rw [List.length_append, prime_factor_count Nat.prime_three] at hcount
  rw [hcount]
  by_cases hfive : r = 5
  · subst r
    rw [prime_factor_count Nat.prime_five]
    decide
  by_cases hshort : r.primeFactorsList.length ≤ 2
  · omega
  have hprod : 2 ^ r.primeFactorsList.length ≤ r :=
    Nat.pow_le_of_le_log hr₀ (primeFactors_length_le_log hr₀)
  have hpow (k : ℕ) : 2 * (1 + (3 + k)) ≤ 2 ^ (3 + k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.add_succ, pow_succ]
      omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r.primeFactorsList.length by omega)
  rw [hk] at hprod ⊢
  exact (hpow k).trans hprod

/-- In a system of three blocks of size at least five, it suffices that the
permutations supported in one block act freely at a point of that block. -/
theorem half_degree_of_three_blocks_with_free_support {n : ℕ}
    (J : Subgroup (Equiv.Perm (Fin n))) [IsPretransitive J (Fin n)] (B : Set (Fin n))
    (hblock : IsBlock J B) (hthree : (orbit J B).ncard = 3) (hsize : 5 ≤ B.ncard)
    (x : Fin n) (hx : x ∈ B)
    (hfree : ∀ g : J, (∀ y ∉ B, g.val y = y) → g.val x = x → g = 1)
    (ih : SmallerHalfDegreeBound n) :
    2 * Group.rank J ≤ n := by
  have hprod := hblock.ncard_block_mul_ncard_orbit_eq ⟨x, hx⟩
  rw [hthree, Nat.card_fin, Nat.mul_comm] at hprod
  have htotal := B.ncard_add_ncard_compl
  rw [Nat.card_fin] at htotal
  apply half_degree_of_faithful_block_complement J B ⟨x, hx⟩ (by omega)
    (stabilizer J x) (hblock.stabilizer_le hx) _ _ ih
  · exact fun g hg => Subtype.ext (hfree g.val hg (mem_stabilizer_iff.mp g.property))
  · rw [index_stabilizer_of_transitive, Nat.card_fin]
    exact (congrArg (fun m : ℕ => 2 * m.primeFactorsList.length) hprod.symm).le.trans
      (three_block_index_cost hsize)

/-- The block as a set with the natural action of its setwise stabilizer. -/
def stabilizedBlock {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    SubMulAction (stabilizer J B) (Fin n) where
  carrier := B
  smul_mem' g x := (mem_stabilizer_set.mp g.property x).mpr

private theorem abelian_normal_fixes_all {G X : Type*} [Group G] [MulAction G X]
    [IsPreprimitive G X] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (g : N) (x : X) (hx : g • x = x) (y : X) : g • y = y := by
  by_cases hf : fixedPoints N X = Set.univ
  · exact mem_fixedPoints.mp (by rw [hf]; exact Set.mem_univ y) g
  · let : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal hf
    obtain ⟨k, rfl⟩ := exists_smul_eq N x y
    rw [← mul_smul, mul_comm' g k, mul_smul, hx]

/-- When the block component is primitive, abelian single-block support acts freely.
Thus every three-block system with such support satisfies the half-degree induction step. -/
theorem half_degree_of_three_blocks_with_abelian_support {n : ℕ}
    (J : Subgroup (Equiv.Perm (Fin n))) [IsPretransitive J (Fin n)] (B : Set (Fin n))
    (hblock : IsBlock J B) (hthree : (orbit J B).ncard = 3) (hsize : 5 ≤ B.ncard)
    [IsPreprimitive (stabilizer J B) (stabilizedBlock J B)]
    [IsMulCommutative (blockComplementPerm J B).ker]
    (ih : SmallerHalfDegreeBound n) :
    2 * Group.rank J ≤ n := by
  obtain ⟨x, hx⟩ := (Set.ncard_pos B.toFinite).mp (by omega)
  apply half_degree_of_three_blocks_with_free_support J B hblock hthree hsize x hx _ ih
  intro g hs hg
  let k : stabilizer J B := ⟨g, hblock.stabilizer_le hx (mem_stabilizer_iff.mpr hg)⟩
  have hk : k ∈ (blockComplementPerm J B).ker := by
    apply Equiv.ext
    intro y
    exact Subtype.ext (hs y.val y.property)
  let t : (blockComplementPerm J B).ker := ⟨k, hk⟩
  let x' : stabilizedBlock J B := ⟨x, hx⟩
  have hfix : t • x' = x' := Subtype.ext hg
  apply Subtype.ext
  apply Equiv.ext
  intro y
  by_cases hy : y ∈ B
  · let y' : stabilizedBlock J B := ⟨y, hy⟩
    exact congrArg Subtype.val (abelian_normal_fixes_all _ t x' hfix y')
  · exact hs y hy

end Erdos1162
