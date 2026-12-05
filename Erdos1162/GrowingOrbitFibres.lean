module

public import Erdos1162.LargeOrbitFibres

/-!
# Large orbit fibres for growing deleted widths

Assuming the coarse count `|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` eventually for every `δ > 0`,
`largeOrbitFibreCount_growing_width` shows that eventually, uniformly over `n = b + w` and
comparison groups `L ≤ S_v` with `0 < v` and `2v ≤ w ≤ 5v`, the count `largeOrbitFibreCount b v L`
at threshold `⌈2^{(v/8 + w/64)b}⌉`, weighted by `2^{wb/64 + (1/16+1/2048)v²}`, is at most
`2^{(1/16 - 1/512)n²}`. The weight includes the exterior cost and an allowance for all comparison
groups.
-/

public section

open Equiv Filter

namespace Erdos1162

private theorem growing_width_exponent {b w v q : ℝ}
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hq : 0 ≤ q) (hw : 2 * v ≤ w)
    (hlo : b / 4 ≤ (q + 1) * v) (hhi : q * v ≤ b / 4) :
    (1 / 16 + 1 / 2048) * (b + (q + 1) * v) ^ 2 -
      q * (v / 8 + w / 64) * b + w * b / 64 + (1/16+1/2048)*v^2 ≤
      (1 / 16 - 1 / 512) * (b + w) ^ 2 := by
  have hw' : 0 ≤ w := by linarith
  have hy : (q + 1) * v - b / 4 ≤ v := by linarith
  have hsq := mul_self_le_mul_self (sub_nonneg.mpr hlo) hy
  have hv2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * v) hw
  have hvar := mul_self_le_mul_self (by positivity : 0 ≤ b + (q + 1) * v)
    (show b + (q + 1) * v ≤ 2 * (b + w) by linarith)
  have hlinear := mul_nonneg (mul_nonneg hq hb) (sub_nonneg.mpr hw)
  have hmix := mul_nonneg hb (sub_nonneg.mpr hw)
  nlinarith only [hsq, hv2, hvar, hlinear, hmix, mul_nonneg hb hw', sq_nonneg w]

/-- Uniformly over growing deleted widths w and comparison actions of degree
between w/5 and w/2, large fibres have a quadratic saving in total degree.
The weight includes the exterior cost and an allowance for all comparison groups. -/
theorem largeOrbitFibreCount_growing_width
    (coarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤ (2 : ℝ) ^ ((1 / 16 + δ) * (n : ℝ) ^ 2)) :
    ∀ᶠ n : ℕ in atTop, ∀ b w v : ℕ, b + w = n → 0 < v → 2 * v ≤ w → w ≤ 5 * v →
      ∀ L : Subgroup (Perm (Fin v)),
        (2 : ℝ) ^ ((w : ℝ) * b / 64 + (1/16+1/2048)*(v:ℝ)^2) *
          largeOrbitFibreCount b v L ⌈(2 : ℝ) ^ (((v : ℝ) / 8 + w / 64) * b)⌉₊ ≤
          (2 : ℝ) ^ ((1 / 16 - 1 / 512) * (n : ℝ) ^ 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (coarse (1 / 2048) (by norm_num))
  filter_upwards [eventually_ge_atTop (5 * N)] with n hn
  rintro b w v rfl hv hw hw' L
  let q := b / (4 * v)
  let m := b + (q + 1) * v
  let x := ((v : ℝ) / 8 + w / 64) * b
  let t := ⌈(2 : ℝ) ^ x⌉₊
  have hsmall : q * (4 * v) ≤ b := Nat.div_mul_le_self ..
  have hlarge : b < (q + 1) * (4 * v) := by
    simpa only [q, Nat.mul_comm (4 * v)] using Nat.lt_mul_div_succ b (by omega : 0 < 4 * v)
  have hm : N ≤ m := by
    have h : v ≤ (q + 1) * v := by nlinarith [Nat.zero_le (q * v)]
    dsimp [m]
    omega
  have hmom : (t : ℝ) ^ q * largeOrbitFibreCount b v L t ≤
      (Nat.card (Subgroup (Perm (Fin m))) : ℝ) := by
    exact_mod_cast orbitQuotientMap_tail_le b v q t L
  have hpow : (2 : ℝ) ^ (x * q) ≤ (t : ℝ) ^ q := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have htail := (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (hmom.trans (hN m hm))
  have hpos : 0 < (2 : ℝ) ^ (x * q) := by positivity
  have hdiv := (le_div_iff₀ hpos).mpr ((mul_comm ..).trans_le htail)
  have h := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (2 : ℝ) ^ ((w : ℝ) * b / 64 + (1/16+1/2048)*(v:ℝ)^2) by positivity)
  apply h.trans
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  dsimp only [m, x]
  push_cast
  have hs : (q : ℝ) * (4 * v) ≤ b := by exact_mod_cast hsmall
  have hl : (b : ℝ) < (q + 1 : ℝ) * (4 * v) := by exact_mod_cast hlarge
  have hwR : 2 * (v : ℝ) ≤ w := by exact_mod_cast hw
  linarith only [growing_width_exponent (Nat.cast_nonneg b) (Nat.cast_nonneg v)
    (Nat.cast_nonneg q) hwR (by linarith only [hl]) (by linarith only [hs])]

end Erdos1162
