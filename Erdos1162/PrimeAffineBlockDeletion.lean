module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.ElementaryWreathPrimeComparison
public import Erdos1162.LargeOddAffineBudget
public import Erdos1162.MinimalBlock
public import Erdos1162.PrimitiveAffineComplement
public import Erdos1162.SplitPrimeActionDeletion
public import Erdos1162.StrictWidthQuotientComparison
import Erdos1162.WreathProductAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Deletion of affine minimal blocks of degree eleven or thirteen

When a transitive `U ≤ S_w` has a minimal block of size `11` or `13` whose block action has a
nontrivial abelian normal subgroup, `prime_eleven_thirteen_affine_block_comparison` compares
quotient-map counts with some `L ≤ S_v` at cost `D·2^(ηb)` where `⌊w/2⌋/4 - η - v/8 ≥ 1/8`. Under
the coarse subgroup bound, the family ratio is then eventually at most `K·2^(-n/256)/n` times the
earlier total ratios, for the subgroups inducing one such action
(`prime_eleven_thirteen_affine_block_local_forward_row`) and for those with such an action below a
cutoff (`bounded_prime_eleven_thirteen_affine_block_forward_row`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private theorem prime_eleven_thirteen_logb_slope {p : ℕ} (hp : p = 11 ∨ p = 13) :
    Real.logb 2 p/p ≤ 3/8 := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpow : (p:ℝ)^8 ≤ (2:ℝ)^(3*p:ℕ) := by
    rcases hp with rfl | rfl <;> norm_num
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < (p:ℝ)^8) hpow
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  apply (div_le_iff₀ hpos).mpr
  push_cast at h
  linarith

private theorem prime_eleven_thirteen_units {p : ℕ} (hp : p = 11 ∨ p = 13) :
    ∃ f : (ZMod p)ˣ →* Perm (Fin 7), Function.Injective f := by
  rcases hp with rfl | rfl
  · exact prime_unit_action_of_coprime_factors (a := 2) (b := 5) (by decide) (by decide) (by decide)
  · exact prime_unit_action_of_coprime_factors (a := 3) (b := 4) (by decide) (by decide) (by decide)

set_option maxHeartbeats 500000 in
/-- The literal eleven- or thirteen-point affine block compresses to seven
labels while retaining the original action on blocks. -/
theorem prime_eleven_thirteen_affine_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hr : Nat.card B = 11 ∨ Nat.card B = 13)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥) :
    ∃ (v : ℕ) (L : Subgroup (Perm (Fin v))) (D η : ℝ), 0 ≤ D ∧
      (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8 ∧
      ∀ b (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L) := by
  classical
  let p := Nat.card B
  let s := Nat.card (blockSystem U B)
  let x₀ : B := ⟨x,hB.mem⟩
  have hp : p.Prime := by
    rcases (show p = 11 ∨ p = 13 from hr) with h | h <;> rw [h] <;> decide
  let : Fact p.Prime := ⟨hp⟩
  have hP := hB.isPreprimitive_inducedGroup
  have hNcard : Nat.card N = p := Nat.card_congr (primitive_commutative_normal_eval_equiv hP x₀ N hN)
  let : IsCyclic N := isCyclic_of_prime_card hNcard
  obtain ⟨u,hu⟩ := prime_eleven_thirteen_units hr
  let e : MulAut N ≃* (ZMod p)ˣ :=
    (IsCyclic.mulAutMulEquiv N).trans (Units.mapEquiv (ZMod.ringEquivCongr hNcard).toMulEquiv)
  let a := primitive_affine_complement_action x₀ N
  have ha : Function.Injective a := primitive_affine_complement_action_injective hP x₀ N hN
  let f := u.comp (e.toMonoidHom.comp a)
  have hf : Function.Injective f := hu.comp (e.injective.comp ha)
  let π := primitive_affine_complement_projection hP x₀ N hN
  let φ := f.comp π
  have hφ : φ.ker = N := by
    rw [← primitive_affine_complement_projection_ker hP x₀ N hN]
    ext g
    change f (π g) = 1 ↔ π g = 1
    rw [← map_one f, hf.eq_iff]
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hφcard : Nat.card φ.ker = p := by rw [hφ,hNcard]
  have hφpow (z : φ.ker) : z^p = 1 := by simpa only [hφcard] using (pow_card_eq_one' (x := z))
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B)
      (inducedGroup U (blockSystem U B)) (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  have hρ' : Function.Injective ρ' := QuotientGroup.kerLift_injective _
  obtain ⟨D,hD⟩ := elementary_wreath_prime_comparison ρ hρ φ p hφpow 1 (by rw [hφcard,pow_one])
  let t : blockSystem U B ≃ Fin s := Finite.equivFin (blockSystem U B)
  let g := (WreathProduct.toPermOfNumbering (Perm (Fin 7)) (inducedGroup U (blockSystem U B)) 7 t).comp ρ'
  have hg : Function.Injective g :=
    (WreathProduct.toPermOfNumbering_injective (B := Perm (Fin 7)) (Q := inducedGroup U (blockSystem U B))
      (by decide) t).comp hρ'
  let η : ℝ := (3/8:ℝ)*s
  refine ⟨7*s,g.range,D,η,by positivity,?_,?_⟩
  · have hw : p*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
    have hp11 : 11 ≤ p := by change 11 ≤ Nat.card B; omega
    have hws : 11*s ≤ w := hw ▸ Nat.mul_le_mul_right s hp11
    have hs : 2 ≤ s := hB.two_le_card_blockSystem
    have hm : 10*s+1 ≤ 2*(w/2) := by omega
    have hmR : (10:ℝ)*s + 1 ≤ 2*((w/2:ℕ):ℝ) := by exact_mod_cast hm
    simp only [η,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hmR]
  intro b J
  have hcount := hD b J
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hg),one_mul] at hcount
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(p:ℝ)^((b/p)*s:ℕ)*Nat.card (OrbitQuotientMap J g.range) := by
    exact_mod_cast hcount
  have hweight := prime_character_power_le_of_logb_slope p b s hp.one_le (3/8)
    (by norm_num) (prime_eleven_thirteen_logb_slope hr)
  exact hreal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity)) (by positivity))

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- A marked orbit with an eleven- or thirteen-point affine fibre has an
exponential forward row under the ordinary coarse subgroup bound. -/
theorem prime_eleven_thirteen_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hr : Nat.card B = 11 ∨ Nat.card B = 13)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨v,L,D,η,hD,hgap,hcount⟩ := prime_eleven_thirteen_affine_block_comparison U hB hr N hN
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v 0 U L D η hD
    (by linarith) (.of_forall fun b J => by simpa only [pow_zero,mul_one] using hcount b J) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (Nat.zero_lt_of_lt x.isLt) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrate : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) b)]

/-- The original minimal fibre is an affine block of degree eleven or thirteen. -/
def HasPrimeElevenThirteenAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ (Nat.card B = 11 ∨ Nat.card B = 13) ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥

/-- The affine block occurs on an actual marked orbit below the given cutoff. -/
def HasBoundedPrimeElevenThirteenAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasPrimeElevenThirteenAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

/-- The same comparison sums over all actual marked actions below the cutoff. -/
theorem bounded_prime_eleven_thirteen_affine_block_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedPrimeElevenThirteenAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasPrimeElevenThirteenAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t) ≤ K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
    obtain ⟨ht,x,B,hB,hr,N,hN,hComm,hNne⟩ := t.2.property
    let := ht
    let := hN
    let := hComm
    exact prime_eleven_thirteen_affine_block_local_forward_row t.2.val hB hr N hNne hcoarse
  choose K hK hrows using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrows] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedPrimeElevenThirteenAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun t : Σ t : T, Rows t => t.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.prime_eleven_thirteen_affine_block_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.prime_eleven_thirteen_affine_block_comparison

/-- info: 'Erdos1162.prime_eleven_thirteen_affine_block_local_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.prime_eleven_thirteen_affine_block_local_forward_row

/-- info: 'Erdos1162.bounded_prime_eleven_thirteen_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_prime_eleven_thirteen_affine_block_forward_row
