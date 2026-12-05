module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.ElementaryWreathPrimeComparison
public import Erdos1162.InversePairComparison
public import Erdos1162.LargeOddAffineBudget
public import Erdos1162.MinimalBlock
public import Erdos1162.PrimitiveAffineComplement
public import Erdos1162.StrictWidthQuotientComparison
import Erdos1162.WreathProductAction
import Mathlib.Tactic

/-!
# Forward rows for large odd affine blocks

Defines `HasLargeOddAffineBlockAction` for transitive actions with a minimal block of odd size at
least 32 whose component has an abelian minimal normal subgroup. `large_odd_affine_block_comparison`
compares orbit quotient map counts at widths `w` and `v` with factor `D·2^{ηb}` and margin
`⌊w/2⌋/4 - η - v/8 ≥ 1/8`. Assuming `|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` eventually for every `δ > 0`, the
local and bounded-width forward rows hold for all sufficiently large `n` in both parities.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

/-- The selected original minimal fibre is odd affine of degree at least thirty-two. -/
def HasLargeOddAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ 32 ≤ Nat.card B ∧ Odd (Nat.card B) ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
        (∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N)

/-- A marked local action below the orbit cutoff has the selected affine block. -/
def HasBoundedLargeOddAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasLargeOddAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

set_option maxHeartbeats 600000 in
/-- The literal affine block action compresses in two elementary layers.
The terminal group still acts on the original block labels. -/
theorem large_odd_affine_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hr : 32 ≤ Nat.card B) (hodd : Odd (Nat.card B))
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ (v : ℕ) (L : Subgroup (Perm (Fin v))) (D η : ℝ), 0 ≤ D ∧
      (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8 ∧
      ∀ b (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L) := by
  classical
  let r := Nat.card B
  let s := Nat.card (blockSystem U B)
  let k := (r-1)/2
  have hr' : 32 ≤ r := hr
  have hk : 0 < k := by dsimp only [k]; omega
  let x₀ : B := ⟨x,hB.mem⟩
  have hP := hB.isPreprimitive_inducedGroup
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  let : Fact p.Prime := ⟨hp⟩
  let := zmodModule hpow
  let d := Module.finrank (ZMod p) (Additive N)
  have hdegree : r = p^d := primitive_affine_degree_eq_prime_pow_finrank hP x₀ N hN hpow
  have hNcard : Nat.card N = r := Nat.card_congr (primitive_commutative_normal_eval_equiv hP x₀ N hN)
  let φ := primitive_affine_complement_projection hP x₀ N hN
  have hφ : φ.ker = N := primitive_affine_complement_projection_ker hP x₀ N hN
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hφpow : ∀ a : φ.ker, a^p = 1 := by rw [hφ]; exact hpow
  have hφcard : Nat.card φ.ker ≤ p^d := by rw [hφ,hNcard,hdegree]
  let PairComparator (m : ℕ) :=
    ∃ ψ : stabilizer (inducedGroup (stabilizer U B) B) x₀ →* Perm (Fin ((m-1)/2)), Nat.card ψ.ker ≤ 2
  have hEx : PairComparator (Nat.card N) := InversePairComparison.exists_comparison
    (primitive_affine_complement_action x₀ N) (primitive_affine_complement_action_injective hP x₀ N hN)
    (hNcard.symm ▸ hodd)
  have hcomp : PairComparator r := hNcard ▸ hEx
  obtain ⟨ψ,hψ⟩ := hcomp
  obtain ⟨hc₂,hpow₂⟩ := commutative_exponent_two_of_card_le_two ψ.ker hψ
  let : IsMulCommutative ψ.ker := hc₂
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B)
      (inducedGroup U (blockSystem U B)) (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  let ρ'' := QuotientGroup.kerLift ((WreathProduct.map ψ).comp ρ')
  have hρ' : Function.Injective ρ' := QuotientGroup.kerLift_injective _
  have hρ'' : Function.Injective ρ'' := QuotientGroup.kerLift_injective _
  obtain ⟨D₁,h₁⟩ := elementary_wreath_prime_comparison ρ hρ φ p hφpow d hφcard
  obtain ⟨D₂,h₂⟩ := elementary_wreath_prime_comparison ρ' hρ' ψ 2 hpow₂ 1 (by simpa using hψ)
  let e : blockSystem U B ≃ Fin s := Finite.equivFin (blockSystem U B)
  let f := (WreathProduct.toPermOfNumbering (Perm (Fin k)) (inducedGroup U (blockSystem U B)) k e).comp ρ''
  have hf : Function.Injective f :=
    (WreathProduct.toPermOfNumbering_injective (B := Perm (Fin k)) (Q := inducedGroup U (blockSystem U B))
      hk e).comp hρ''
  let η : ℝ := ((5/9:ℝ)*d+1/2)*s
  refine ⟨k*s,f.range,((D₁*D₂:ℕ):ℝ),η,by positivity,?_,?_⟩
  · have hw : r*s=w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
    simpa only [η,k] using large_odd_affine_block_margin
      (large_odd_affine_degree_dimension_budget hr hodd hp hdegree) hodd hB.two_le_card_blockSystem hw
  intro b J
  have h₂' := h₂ b J
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h₂'
  have hcount := (h₁ b J).trans (Nat.mul_le_mul_left _ h₂')
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D₁*D₂:ℕ):ℝ)*((p:ℝ)^((b/p)*(d*s):ℕ)*(2:ℝ)^((b/2)*s:ℕ))*
        Nat.card (OrbitQuotientMap J f.range) := by
    exact_mod_cast hcount.trans_eq (by simp only [one_mul,s]; ring)
  have hp₁ := prime_character_power_le_of_logb_slope p b (d*s) hp.one_le (5/9) (by norm_num)
    (prime_character_logb_slope_le hp.two_le)
  have hp₂ := prime_character_power_le_of_logb_slope 2 b s (by decide) (1/2) (by norm_num) (by
    norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)])
  have hweight : (p:ℝ)^((b/p)*(d*s):ℕ)*(2:ℝ)^((b/2)*s:ℕ) ≤ (2:ℝ)^(η*b) := by
    apply (mul_le_mul hp₁ hp₂ (by positivity) (by positivity)).trans
    rw [← Real.rpow_add (by norm_num)]
    have hη : (5/9:ℝ)*((d*s:ℕ):ℝ)*b + (1/2:ℝ)*s*b = η*b := by
      dsimp [η]
      push_cast
      ring
    rw [hη]
  exact hreal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity)) (by positivity))

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- Both ambient parities have an exponential forward row for a marked
large odd affine fibre, under the ordinary coarse subgroup bound. -/
theorem large_odd_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasLargeOddAffineBlockAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨ht,x,B,hB,hr,hodd,N,hN,hne,hComm,hmin⟩ := hU
  let := ht
  let := hN
  let := hComm
  obtain ⟨v,L,D,η,hD,hgap,hcount⟩ := large_odd_affine_block_comparison U hB hr hodd N hne hmin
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

/-- The same comparison sums over the finite menu below an arbitrary cutoff. -/
theorem bounded_large_odd_affine_block_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedLargeOddAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasLargeOddAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => large_odd_affine_block_local_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedLargeOddAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun H J he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.bounded_large_odd_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_large_odd_affine_block_forward_row
