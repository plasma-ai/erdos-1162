module

public import Erdos1162.GrowingOrbitFibres
public import Erdos1162.OctetFactorialReserve
import Erdos1162.TransitiveGeneratorBudget

/-!
# Aggregate of the large-width orbit fibres

`largeWidthFibreSum n` sums the weighted comparator fibres over deleted widths, comparator degrees,
groups and exteriors. Assuming Roney-Dougal and Tracey's estimate `|Sub(S_n)| ≤ 2^(n²/16 + β n √n)`
for some `β` and every `n ≥ 2`, `coarse_subgroup_count_of_sqrt_error` gives the eventual upper bound
`2^((1/16+δ)n²)` for every `δ > 0`. Under the same assumption, `largeWidthFibreSum_exponential`
gives `C > 0` such that eventually
`n! · largeWidthFibreSum n ≤ C · subgroupCountBenchmark n · 2^(-n²/2048)`.
-/

@[expose] public section

open Equiv Filter

namespace Erdos1162

/-- Sum of the large comparator fibres over all deleted widths, comparator
degrees, literal comparator groups and labelled exteriors. -/
noncomputable def largeWidthFibreSum (n : ℕ) : ℝ :=
  ∑ w : Fin (n+1), ∑ v : Fin (n+1), if 0 < v.val ∧ 2*v.val ≤ w.val ∧ w.val ≤ 5*v.val then
    let b := n-w.val
    ∑ L : Subgroup (Perm (Fin v.val)), (2:ℝ)^((w.val:ℝ)*b/64) *
      largeOrbitFibreCount b v.val L ⌈(2:ℝ)^(((v.val:ℝ)/8+w.val/64)*b)⌉₊
    else 0

/-- Roney-Dougal and Tracey's stated error in the exponent implies the coarse
count input at every positive quadratic tolerance. -/
theorem coarse_subgroup_count_of_sqrt_error
    (h : ∃ β : ℝ, ∀ n : ℕ, 2 ≤ n → (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤
        (2:ℝ)^((n:ℝ)^2/16+β*n*Real.sqrt n)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  obtain ⟨β,hβ⟩ := h
  intro δ hδ
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (β/δ)]
    with n hn hroot
  apply (hβ n hn).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change β/δ ≤ Real.sqrt (n:ℝ) at hroot
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hroot)
    (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg (n:ℝ)))
  nlinarith only [hs, show (n:ℝ)*δ*(Real.sqrt n)^2 = (n:ℝ)^2*δ by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring]

private theorem comparator_count_envelope {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᶠ v : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin v))) : ℝ) ≤ (2:ℝ)^(a*(v:ℝ)^2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : ℕ, (Nat.card (Subgroup (Perm (Fin v))) : ℝ) ≤ C*(2:ℝ)^(a*(v:ℝ)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let count (v : ℕ) : ℝ := Nat.card (Subgroup (Perm (Fin v)))
  let C := 1 + ∑ v ∈ Finset.range N, count v
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  refine ⟨C,hC,fun v => ?_⟩
  by_cases hv : v < N
  · have hle := Finset.single_le_sum (f := count) (fun i _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hv)
    exact (show count v ≤ C by dsimp only [C]; linarith).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by norm_num) (mul_nonneg ha (sq_nonneg _))))
  · exact (hN v (le_of_not_gt hv)).trans (le_mul_of_one_le_left (by positivity) hC)

private theorem binary_square_le_benchmark (n : ℕ) : (2 : ℝ)^((n/4:ℕ)^2) ≤ subgroupCountBenchmark n := by
  let V := Submodule (ZMod 2) (Fin (n/2) → ZMod 2)
  let x := Classical.choice (inferInstance : Nonempty (LabelledConfiguration (n/2) (decide (n%2=1))))
  let f : V → LabelledConfiguration (n/2) (decide (n%2=1)) := fun S => ⟨x.1, x.2.1, S⟩
  have hi : Function.Injective f := fun _ _ h =>
    congrArg (fun y : LabelledConfiguration (n/2) (decide (n%2=1)) => y.2.2) h
  rw [← card_configuration_eq_benchmark]
  exact_mod_cast (binary_square_le_card_subspaces n).trans (Nat.card_le_card_of_injective f hi)

/-- The combined large-fibre term has a quadratic saving in the exponent against the
labelled benchmark even after allowing n! placements. The only group-count
hypothesis here is the ordinary coarse estimate with its published exponent. -/
theorem largeWidthFibreSum_exponential
    (coarse : ∃ β : ℝ, ∀ n : ℕ, 2 ≤ n → (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤
        (2:ℝ)^((n:ℝ)^2/16+β*n*Real.sqrt n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n.factorial : ℝ) * largeWidthFibreSum n ≤ C * subgroupCountBenchmark n * (2:ℝ)^(-((n:ℝ)^2/2048)) := by
  have hc := coarse_subgroup_count_of_sqrt_error coarse
  obtain ⟨C,hC,hv⟩ := comparator_count_envelope (by norm_num : (0:ℝ)≤1/16+1/2048)
    (hc (1/2048) (by norm_num))
  have hfact := transitiveSylowBudget_eventually (1/2048) (by norm_num)
  refine ⟨C,by linarith,?_⟩
  filter_upwards [largeOrbitFibreCount_growing_width hc, hfact, eventually_ge_atTop 4096] with n h hfn hn
  let z := (2:ℝ)^((1/16-1/512)*(n:ℝ)^2)
  have hsum : largeWidthFibreSum n ≤ (n+1:ℝ)^2*(C*z) := by
    unfold largeWidthFibreSum
    calc
      _ ≤ ∑ _w : Fin (n+1), ∑ _v : Fin (n+1), C*z := by
        apply Finset.sum_le_sum
        intro w _
        apply Finset.sum_le_sum
        intro v _
        split_ifs with hwidth
        · obtain ⟨hp,hw,hw'⟩ := hwidth
          let a := (1/16+1/2048:ℝ)*(v.val:ℝ)^2
          have hz : 0 < (2:ℝ)^a := by positivity
          have hL (L : Subgroup (Perm (Fin v.val))) := h (n-w.val) w.val v.val (by omega) hp hw hw' L
          have hterm (L : Subgroup (Perm (Fin v.val))) :
              (2:ℝ)^((w.val:ℝ)*(n-w.val:ℕ)/64) * largeOrbitFibreCount (n-w.val) v.val L
                ⌈(2:ℝ)^(((v.val:ℝ)/8+w.val/64)*(n-w.val:ℕ))⌉₊ ≤ z / (2:ℝ)^a := by
            apply (le_div_iff₀ hz).mpr
            simpa only [Real.rpow_add (by norm_num : (0:ℝ)<2), a, z, mul_right_comm] using hL L
          apply (Finset.sum_le_sum (fun L _ => hterm L)).trans
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
          apply (mul_le_mul_of_nonneg_right (hv v.val) (by positivity : 0 ≤ z/(2:ℝ)^a)).trans_eq
          change C*(2:ℝ)^a*(z/(2:ℝ)^a) = C*z
          field_simp
        · positivity
      _ = _ := by simp [pow_two]; ring
  have hfac : (n.factorial : ℝ) ≤ (2:ℝ)^((1/2048)*(n:ℝ)^2) := by
    apply le_trans _ hfn
    exact_mod_cast Nat.le_mul_of_pos_right n.factorial (by positivity)
  have hpoly : (n+1:ℝ)^2 ≤ (2:ℝ)^(2*(n:ℝ)) := by
    have hb : n+1 ≤ 2^n := n.lt_two_pow_self
    have he : (n+1:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hb
    rw [mul_comm (2:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) he 2
  have hbudget := mul_le_mul hfac hpoly (by positivity) (by positivity)
  let k := n/4
  have hk : (n:ℝ)-3 ≤ 4*(k:ℝ) := by
    have : n ≤ 4*k+3 := by dsimp [k]; omega
    have hb : (n:ℝ) ≤ 4*(k:ℝ)+3 := by exact_mod_cast this
    linarith
  have hn' : (4096:ℝ) ≤ n := by exact_mod_cast hn
  have hex : (1/2048)*(n:ℝ)^2 + 2*n + (1/16-1/512)*(n:ℝ)^2 ≤ (k:ℝ)^2-(n:ℝ)^2/2048 := by
    nlinarith only [mul_self_le_mul_self (show 0 ≤ (n:ℝ)-3 by linarith) hk,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]
  calc
    _ ≤ (n.factorial : ℝ) * ((n+1:ℝ)^2*(C*z)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = C*((n.factorial*(n+1:ℝ)^2)*z) := by ring
    _ ≤ C*((((2:ℝ)^((1/2048)*(n:ℝ)^2))*(2:ℝ)^(2*(n:ℝ)))*z) := by gcongr
    _ = C*(2:ℝ)^((1/2048)*(n:ℝ)^2+2*n+(1/16-1/512)*(n:ℝ)^2) := by
      simp only [Real.rpow_add (by norm_num : (0:ℝ)<2), z]
    _ ≤ C*(2:ℝ)^((k:ℝ)^2-(n:ℝ)^2/2048) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex) (by linarith)
    _ ≤ _ := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ)<2), ← Nat.cast_pow, Real.rpow_natCast, ← mul_assoc]
      gcongr
      exact binary_square_le_benchmark n

end Erdos1162
