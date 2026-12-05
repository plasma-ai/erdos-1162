module

public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.FivePermutationRank
public import Erdos1162.MarkedComparator
public import Erdos1162.SemisimpleCoverWeight
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion of regular five-cycle orbits

For subgroups inducing a cyclic group of order five on five marked points, `regular_five_deletion`
eventually bounds the family ratio at `b+5` by `K·2^(-b/200)` times the total ratio at `b`. The
eventual forward bound uses `K·2^(-n/800)/n` times the sum of earlier total ratios. For a local
action of positive width, `regular_five_marked_predecessor_forward` and
`regular_five_semisimple_predecessor_forward` give the coefficient `K·2^(-n/1600)/n` when a
comparator on one fewer label retains a regular five-cycle orbit and supplies, respectively, a
polynomial quotient-map comparison or a semisimple quotient cover.
-/

@[expose] public section

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

local instance {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q] : Finite (G →* Q) :=
  Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

/-- A subgroup induces a cyclic group of order five on a marked support. -/
def HasRegularFiveCycle {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ L : Subgroup (Perm (Fin 5)),
    Nonempty (L ≃* Multiplicative (ZMod 5)) ∧ ∃ u, InducesLocalAction H u L

private theorem regularFive_quotient_maps_le {b z : ℕ} (J : Subgroup (Perm (Fin b)))
    (L : Subgroup (Perm (Fin 5))) (iso : L ≃* Multiplicative (ZMod 5))
    (hhom : Nat.card (J →* Multiplicative (ZMod 5)) ≤ z) :
    Nat.card (OrbitQuotientMap J L) ≤
      Nat.card {N : Subgroup (Multiplicative (ZMod 5)) // N.Normal} * z := by
  classical
  let A := Multiplicative (ZMod 5)
  have hA : Nat.card A = 5 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5)
  let : Fact (Nat.card A).Prime := ⟨by rw [hA]; decide⟩
  let : Fintype {N : Subgroup A // N.Normal} := Fintype.ofFinite _
  rw [orbit_quotient_maps_congr J iso, OrbitQuotientMap, Nat.card_sigma]
  calc
    _ ≤ ∑ _ : {N : Subgroup A // N.Normal}, z := by
      apply Finset.sum_le_sum
      intro N _
      let := N.property
      have h : ∃ f : (A ⧸ N.val) →* A, Function.Injective f := by
        rcases Subgroup.eq_bot_or_eq_top_of_prime_card N.val with h | h
        · let e := (QuotientGroup.quotientMulEquivOfEq h).trans
            (QuotientGroup.quotientBot (G := A))
          exact ⟨e.toMonoidHom, e.injective⟩
        · obtain ⟨N, hN⟩ := N
          change N = ⊤ at h
          subst N
          let := QuotientGroup.subsingleton_quotient_top (G := A)
          exact ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩
      obtain ⟨f, hf⟩ := h
      let inject (g : {g : J →* (A ⧸ N.val) // Function.Surjective g}) : J →* A :=
        f.comp g.val
      apply (Nat.card_le_card_of_injective inject ?_).trans hhom
      intro g k h
      exact Subtype.ext (MonoidHom.ext fun j => hf (DFunLike.congr_fun h j))
    _ = _ := by
      change (∑ _ : {N : Subgroup A // N.Normal}, z) =
        Nat.card {N : Subgroup A // N.Normal} * z
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

private theorem five_pow_floor_le (b : ℕ) :
    (5:ℝ)^(21*b/100) ≤ (2:ℝ)^((49/100:ℝ)*b) := by
  have h : (5:ℝ) ≤ (2:ℝ)^(7/3:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity)
      (by norm_num : (0:ℝ) < 3)).mp
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  apply (pow_le_pow_left₀ (by norm_num) h _).trans
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdiv : ((21*b/100:ℕ):ℝ) ≤ (21*(b:ℝ))/100 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 100)).mpr
    exact_mod_cast Nat.div_mul_le_self (21*b) 100
  linarith

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem count_ratio_eq_totalRatio (n : ℕ) :
    (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n =
      subgroupFamilyRatio n (fun _ => True) := by
  simp [subgroupFamilyRatio]

/-- The whole regular five-point family is controlled by its exterior count. -/
theorem regular_five_deletion :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+5) HasRegularFiveCycle ≤
        K*(2:ℝ)^(-(1/200:ℝ)*b)*totalRatio b := by
  classical
  let : Fintype (Subgroup (Perm (Fin 5))) := Fintype.ofFinite _
  let A := Finset.univ.filter (fun L : Subgroup (Perm (Fin 5)) =>
    Nonempty (L ≃* Multiplicative (ZMod 5)))
  let D := Nat.card {N : Subgroup (Multiplicative (ZMod 5)) // N.Normal}
  have hpred (b : ℕ) :
      (fun H : Subgroup (Perm (Fin (b+5))) => HasLocalActionIn A H) =
        HasRegularFiveCycle := by
    funext H
    apply propext
    simp [A, HasLocalActionIn, HasRegularFiveCycle]
  obtain ⟨K, hK, hrow⟩ := strict_width_cold_budget 5 (A.card*D) (49/100)
    (by positivity) (by norm_num)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hrow] with b hb
  let L : Subgroup (Perm (Fin 0)) := ⊥
  have hL (J : Subgroup (Perm (Fin b))) : 1 ≤ Nat.card (OrbitQuotientMap J L) := by
    let : Nonempty (OrbitQuotientMap J L) := ⟨⟨⟨⊤, inferInstance⟩, 1, by
      let := QuotientGroup.subsingleton_quotient_top (G := L)
      exact fun q => ⟨1, Subsingleton.elim _ _⟩⟩⟩
    exact Nat.card_pos
  have hcount := card_compared_local_actions_le (b := b) (v := 0)
    (D := D*5^(21*b/100)) A (fun U hU => by
      have hi : Nonempty (U ≃* Multiplicative (ZMod 5)) := (Finset.mem_filter.mp hU).2
      refine ⟨L, fun J => ?_⟩
      exact (regularFive_quotient_maps_le J U hi.some (card_perm_hom_cyclic_five_le b J)).trans
        (Nat.le_mul_of_pos_right _ (hL J)))
  simp only [hpred b, Nat.add_zero] at hcount
  have hreal : (Nat.card {H : Subgroup (Perm (Fin (b+5))) // HasRegularFiveCycle H}:ℝ) ≤
      ((b+5).descFactorial 5:ℝ) * ((A.card*D)*(5:ℝ)^(21*b/100)) *
        Nat.card (Subgroup (Perm (Fin b))) := by
    rw [mul_assoc (A.card:ℝ) (D:ℝ)]
    exact_mod_cast hcount
  rw [← count_ratio_eq_totalRatio b, subgroupFamilyRatio]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le
    _ ≤ (((b+5).descFactorial 5:ℝ) * ((A.card*D)*(2:ℝ)^((49/100:ℝ)*b)) *
        Nat.card (Subgroup (Perm (Fin b)))) / subgroupCountBenchmark (b+5) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      gcongr
      exact five_pow_floor_le b
    _ ≤ _ := by
      norm_num at hb ⊢
      exact hb

/-- A regular five-cycle orbit contributes an exponentially small coefficient
to the sum of the ratios in earlier degrees. -/
theorem regular_five_forward :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasRegularFiveCycle ≤
        K*(2:ℝ)^(-(1/800:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨K, hK, hrow⟩ := regular_five_deletion
  refine ⟨K, hK, ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 5).eventually hrow, eventually_ge_atTop 10,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0:ℝ) < 1/400 by norm_num)]
    with n hn hsize hdecay
  let b := n-5
  have hnb : b+5 = n := by dsimp [b]; omega
  have hbn : b < n := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : totalRatio b ≤ ∑ m ∈ Finset.range n, totalRatio m :=
    Finset.single_le_sum (f := totalRatio) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/200:ℝ)*b) ≤ (2:ℝ)^(-(1/400:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/400:ℝ)*n) ≤ (2:ℝ)^(-(1/800:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    have h := mul_le_mul_of_nonneg_right hdecay
      (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/400:ℝ)*n))
    rw [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/400:ℝ)*n/2+-(1/400:ℝ)*n = -(1/800:ℝ)*n by ring] at h
    norm_num at h ⊢
    exact h
  change subgroupFamilyRatio (b+5) HasRegularFiveCycle ≤ _ at hn
  rw [hnb] at hn
  exact hn.trans (by
    calc
      _ ≤ (K*((2:ℝ)^(-(1/800:ℝ)*n)/n))*∑ m ∈ Finset.range n, totalRatio m :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
          (familyRatio_nonneg b _) (by positivity)
      _ = _ := by ring)

/-- A point-stabilizer comparator retaining a regular five-cycle inherits
the forward row through polynomially many choices of a local lift. -/
theorem regular_five_marked_predecessor_forward {w D d : ℕ}
    (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (L : Subgroup (Perm (Fin (w-1)))) (hL : HasRegularFiveCycle L)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        (D*(b+1)^d)*Nat.card (OrbitQuotientMap J L)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/1600:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨T, hT, j, hj⟩ := hL
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n))) (h : ∃ u, InducesLocalAction H u L) :
      HasRegularFiveCycle H := by
    obtain ⟨u, hu⟩ := h
    exact ⟨T, hT, j.trans u, hu.trans_support hj⟩
  obtain ⟨C, hC, hrow⟩ := regular_five_forward
  have hcmp := subgroupFamilyRatio_le_marked_predecessor hw U L
    (fun _ => HasRegularFiveCycle) hmark hcomp
  have h := subgroupFamilyRatio_forward_of_predecessor (fun _ => HasRegularFiveCycle)
    (fun _ H => ∃ u, InducesLocalAction H u U) (w+d+3) (64*(D:ℝ)) C (1/800)
    (by positivity) hC (by norm_num) hcmp (by
      simpa only [← count_ratio_eq_totalRatio] using hrow)
  simpa only [show (1/800:ℝ)/2 = 1/1600 by norm_num, count_ratio_eq_totalRatio] using h

/-- A semisimple quotient comparison on one fewer label preserves the
regular-five forward bound when the comparator retains such an orbit. -/
theorem regular_five_semisimple_predecessor_forward {w : ℕ}
    (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (M : Subgroup U) [M.Normal] (S : DirectPowerDecomposition M)
    (L : Subgroup (Perm (Fin (w-1)))) (hL : HasRegularFiveCycle L)
    (p : L →* U ⧸ M) (hp : Function.Surjective p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/1600:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  apply regular_five_marked_predecessor_forward hw U L hL (d := 2*S.n)
    (D := Nat.card {N : Subgroup M // N.Normal} *
      (1 + Nat.card (MulAut S.T))^S.n * Nat.card M ^ Group.rank (U ⧸ M))
    (fun _ J => orbitQuotientMap_le_semisimple_cover J M S L p hp)

end Erdos1162

/-- info: 'Erdos1162.regular_five_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.regular_five_forward

/-- info: 'Erdos1162.regular_five_semisimple_predecessor_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.regular_five_semisimple_predecessor_forward
