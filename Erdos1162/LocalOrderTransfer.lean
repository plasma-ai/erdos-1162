module

public import Erdos1162.ConfigurationLocalLimit
public import Erdos1162.OrderCoupling
import Erdos1162.ConfigurationValidity

/-!
# Transfer of the order local limit to subgroups

For a Boolean marker `s`, `conditionalOrderAtom` gives the conditional probability at a given binary
exponent when the odd part `3^s` occurs, and is zero at every exponent otherwise. Suppose `r → ∞`,
eventually `⌊n/2⌋ = r/2 + r²/3 + r⁴/96`, and the marker eventually selects odd part three only when
`n` is odd. For order-preserving embeddings of full configurations into finite families with
exponentially small relative counting error against `subgroupCountBenchmark n`,
`exponent_local_limit_of_embedding` gives a Gaussian local limit uniform over integer exponents, and
`subgroup_exponent_local_limit_of_exponential_count` specializes it to subgroups of `S_n`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

private theorem projection_failure_scaled :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * uniformFraction (fun x : DegreeConfiguration n => ¬ConfigurationFull x))
      atTop (𝓝 0) := by
  let m (n : ℕ) := (n/2)/4
  have hm : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun b => ⟨8*b, fun n h => by dsimp [m]; omega⟩
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hm).const_mul 327680
  rw [mul_zero] at ht
  apply squeeze_zero' (.of_forall fun n => by unfold uniformFraction; positivity) _ ht
  filter_upwards [eventually_ge_atTop 8] with n hn
  have h := configurationFull_failure_le (n/2) (decide (n%2=1))
  have h₁ : (n:ℝ) ≤ 16*(m n : ℝ) := by exact_mod_cast (show n ≤ 16*m n by dsimp [m]; omega)
  have h₂ : ((n/2 : ℕ):ℝ)+1 ≤ 16*(m n : ℝ) := by exact_mod_cast (show n/2+1 ≤ 16*m n by dsimp [m]; omega)
  have hp := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) h₁ 2) h₂ (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_right hp (show 0 ≤ 80*(1/2:ℝ)^(m n) by positivity)
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))).trans
  change _ ≤ 327680 * ((m n : ℝ)^3 * (1/2:ℝ)^(m n))
  dsimp only [m] at *
  linarith only [he]

private theorem scaled_exponential_count {a : ℕ → ℝ} {c K : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, |a n-1| ≤ K*(2:ℝ)^(-c*(n:ℝ))) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * |a n-1|) atTop (𝓝 0) := by
  let z := (2:ℝ)^(-c)
  have hz : 0 ≤ z := by positivity
  have hz₁ : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hz hz₁).const_mul |K|
  rw [mul_zero] at ht
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ ht
  filter_upwards [h] with n hn
  have he : (2:ℝ)^(-c*(n:ℝ)) = z^n := by rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rw [he] at hn
  change _ ≤ |K| * ((n:ℝ)^2*z^n)
  exact (mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (sq_nonneg _)).trans_eq (by ring)

/-- Probability at one binary exponent conditional on the stated odd part
for a uniform sample of finite objects with the indicated orders. -/
noncomputable def conditionalOrderAtom {A : Type*} [Finite A] (order : A → ℕ) (s : Bool) (h : ℤ) : ℝ :=
  uniformFraction (fun x => oddOrderPart (order x) = 3^s.toNat ∧ ((order x).factorization 2 : ℤ) = h) /
    uniformFraction (fun x => oddOrderPart (order x) = 3^s.toNat)

/-- An order-preserving embedding of the full configurations transfers the
local limit to any family with exponentially small relative counting error.
This includes conditioning on the rare odd-degree power-of-two sector. -/
theorem exponent_local_limit_of_embedding {A : ℕ → Type*} [∀ n, Finite (A n)] [∀ n, Nonempty (A n)]
    (order : (n : ℕ) → A n → ℕ) (e : ∀ n, {x : DegreeConfiguration n // ConfigurationFull x} ↪ A n)
    (he : ∀ n x, order n (e n x) = configurationOrder x.val)
    {c K : ℝ} (hc : 0 < c) (count : ∀ᶠ n : ℕ in atTop,
      |(Nat.card (A n) : ℝ)/subgroupCountBenchmark n - 1| ≤ K*(2:ℝ)^(-c*(n:ℝ)))
    {r : ℕ → ℝ≥0} (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hR : ∀ᶠ n in atTop, ((n/2 : ℕ) : ℝ) = (r n : ℝ)/2 + (r n : ℝ)^2/3 + (r n : ℝ)^4/96)
    (s : ℕ → Bool) (hfit : ∀ᶠ n in atTop, s n = true → n%2 = 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h : ℤ,
      |((r n : ℝ)/Real.sqrt 24) * conditionalOrderAtom (order n) (s n) h -
        gaussianPDFReal 0 1 (((h : ℝ)-center n (r n))/((r n : ℝ)/Real.sqrt 24))| < ε := by
  let δ (n : ℕ) := uniformFraction (fun x : DegreeConfiguration n => ¬ConfigurationFull x) +
    |(Nat.card (A n) : ℝ)/subgroupCountBenchmark n-1|
  have hδ₀ (n) : 0 ≤ δ n := by dsimp [δ, uniformFraction]; positivity
  have hδ : Tendsto (fun n : ℕ => (n:ℝ)^2*δ n) atTop (𝓝 0) := by
    simpa [δ, mul_add] using projection_failure_scaled.add (scaled_exponential_count hc count)
  have hcouple (n : ℕ) (P : ℕ → Prop) :
      |uniformFraction (fun x : DegreeConfiguration n => P (configurationOrder x)) -
        uniformFraction (fun x : A n => P (order n x))| ≤ δ n := by
    apply (uniformFraction_coupling_error ConfigurationFull (e n) _ _ (fun x => by
      change P (configurationOrder x.val) ↔ P (order n (e n x))
      rw [he])).trans
    rw [card_configuration_eq_benchmark]
    exact add_le_add le_rfl (max_le (abs_nonneg _) (le_abs_self _))
  have hs : ∀ᶠ n in atTop, (s n).toNat ≤ 1 := .of_forall fun n => by cases s n <;> decide
  intro ε hε
  filter_upwards [eventually_ge_atTop 2, hr.eventually_gt_atTop 1, hR, hfit,
    sectorProbability_lower hr hR, hδ.eventually_lt_const (lt_min (by norm_num : (0:ℝ)<1/6) (show 0 < ε/16 by positivity)),
    idealOrder_exponent_local_limit hr (fun n => (s n).toNat) hs hR (ε/2) (by positivity)]
    with n hn hrn hRn hsn hlower hsmall hlocal
  intro h
  let R := n/2
  let parity := decide (n%2=1)
  let r₀ : ℝ := r n
  let σ := r₀/Real.sqrt 24
  let p := sectorProbability (r n) R parity (s n)
  let q := (idealOrderMeasure (r n) R (s n).toNat).real {x | (x.2+x.1.1.1.1+x.1.2 : ℤ) = h}
  let sector (m : ℕ) := oddOrderPart m = 3^(s n).toNat
  let atom (m : ℕ) := sector m ∧ (m.factorization 2 : ℤ) = h
  let a := uniformFraction (fun x : A n => sector (order n x))
  let b := uniformFraction (fun x : A n => atom (order n x))
  have hw : 1 ≤ 3*r₀*p := hlower parity (s n) (fun h => decide_eq_true (hsn h))
  have hrpos : 0 < r n := by change (0:ℝ) < r n; linarith
  have hp : 0 < p := pos_of_mul_pos_right (by linarith only [hw] : 0 < (3*r₀)*p) (by dsimp [r₀]; positivity)
  have hpa : |p-a| ≤ δ n := by
    simpa only [sector, configuration_oddOrderPart_probability hrpos _ (by omega : 1 ≤ n/2)] using hcouple n sector
  have hpb : |p*q-b| ≤ δ n := by
    simpa only [atom, sector, configuration_exponent_joint hrpos] using hcouple n atom
  have hrle : r₀ ≤ (n:ℝ) := by
    have hh : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2)≤n by omega)
    dsimp [r₀]
    linarith only [hh, hRn, sq_nonneg (r n : ℝ), show 0 ≤ (r n : ℝ)^4 by positivity]
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hrd : r₀*δ n ≤ (n:ℝ)^2*δ n :=
    mul_le_mul_of_nonneg_right (hrle.trans (by nlinarith [sq_nonneg ((n:ℝ)-1)])) (hδ₀ n)
  have ha : 0 < a := by
    by_contra! hz
    have hh := (abs_le.mp hpa).2
    have hp' : p ≤ δ n := by linarith
    have h' := mul_le_mul_of_nonneg_left hp' (show 0 ≤ r₀ by dsimp [r₀]; positivity)
    linarith only [h', hw, hrd, hsmall.trans_le (min_le_left _ _)]
  have hb₀ : 0 ≤ b := by dsimp [b, uniformFraction]; positivity
  have hba : b ≤ a := by
    unfold b a uniformFraction
    apply div_le_div_of_nonneg_right _ (by positivity)
    let incl : {x : A n // atom (order n x)} → {x : A n // sector (order n x)} := fun x => ⟨x.val, x.property.1⟩
    exact_mod_cast Nat.card_le_card_of_injective incl (fun _ _ ht => Subtype.ext (congrArg (fun x : {x : A n // sector (order n x)} => x.val) ht))
  have hdiff := normalized_mass_error hp ha hb₀ hba hpb hpa
  rw [mul_div_cancel_left₀ _ hp.ne', abs_sub_comm] at hdiff
  have hσ₀ : 0 ≤ σ := by dsimp [σ, r₀]; positivity
  have hσ : σ ≤ r₀ := div_le_self (by dsimp [r₀]; positivity)
    ((Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num))
  have hcost : σ * (2*δ n/p) ≤ 6*(n:ℝ)^2*δ n := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have hs' := (mul_le_mul hσ hrle (by dsimp [r₀]; positivity) (by positivity : 0 ≤ r₀)).trans (mul_le_mul_of_nonneg_right hrle (Nat.cast_nonneg n))
    have hx := mul_le_mul_of_nonneg_left hw (mul_nonneg hσ₀ (show 0 ≤ 2*δ n by positivity [hδ₀ n]))
    rw [mul_one] at hx
    have hy := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 6*(δ n*p) by positivity [hδ₀ n])
    linarith only [hx, hy]
  have herr : |σ*(b/a)-σ*q| < ε/2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hσ₀]
    apply ((mul_le_mul_of_nonneg_left hdiff hσ₀).trans hcost).trans_lt
    linarith only [hsmall.trans_le (min_le_right _ _), hε]
  change |σ*(b/a)-_| < ε
  exact (abs_sub_le _ (σ*q) _).trans_lt ((add_lt_add herr (hlocal h)).trans_eq (by ring))

/-- For uniform actual subgroups, the exponential count estimate suffices for
the local Gaussian order law after conditioning on either admissible odd part. -/
theorem subgroup_exponent_local_limit_of_exponential_count {c K : ℝ} (hc : 0 < c)
    (count : ∀ᶠ n : ℕ in atTop,
      |(Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ)/subgroupCountBenchmark n - 1| ≤ K*(2:ℝ)^(-c*(n:ℝ)))
    {r : ℕ → ℝ≥0} (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hR : ∀ᶠ n in atTop, ((n/2 : ℕ) : ℝ) = (r n : ℝ)/2 + (r n : ℝ)^2/3 + (r n : ℝ)^4/96)
    (s : ℕ → Bool) (hfit : ∀ᶠ n in atTop, s n = true → n%2 = 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h : ℤ,
      |((r n : ℝ)/Real.sqrt 24) * conditionalOrderAtom (fun H : Subgroup (Equiv.Perm (Fin n)) => Nat.card H) (s n) h -
        gaussianPDFReal 0 1 (((h : ℝ)-center n (r n))/((r n : ℝ)/Real.sqrt 24))| < ε :=
  exponent_local_limit_of_embedding (fun n (H : Subgroup (Equiv.Perm (Fin n))) => Nat.card H)
    configurationEmbedding card_configurationEmbedding hc count hr hR s hfit

end Erdos1162
