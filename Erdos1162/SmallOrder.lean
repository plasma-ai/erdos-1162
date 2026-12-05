module

public import Erdos1162.LowRankUpperBound
public import Erdos1162.RemainderCount
import Erdos1162.AbelianOrbitBudget
import Erdos1162.TransitiveGeneration
import Mathlib.Data.SetLike.Fintype

/-!
# Subgroups of small order are rare

The fraction of subgroups of `S_n` of order at most `2^(lowRankCutoff n)` tends to zero
(`smallOrder_fraction_tendsto_zero`). The fraction of subgroups of order at most any fixed bound `B`
also tends to zero (`boundedOrder_fraction_tendsto_zero`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

private theorem smallOrder_fraction_tendsto_of_eventually_le (bound : ℕ → ℕ)
    (hbound : ∀ᶠ n : ℕ in atTop, bound n ≤ 2 ^ lowRankCutoff n) :
    Tendsto (fun n => fraction n (fun H => Nat.card H ≤ bound n)) atTop (𝓝 0) := by
  have hlow := fraction_tendsto_zero_of_subgroupFamilyRatio
    (fun n H => Group.rank H ≤ lowRankCutoff n) lowRankSubgroupCount_div_benchmark_tendsto
  apply squeeze_zero' (.of_forall fun n => by unfold fraction; positivity) _ hlow
  filter_upwards [hbound] with n hn
  let f (H : {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H ≤ bound n}) :
      {H : Subgroup (Equiv.Perm (Fin n)) // Group.rank H ≤ lowRankCutoff n} :=
    ⟨H.1, (rank_le_natLog_card H.1).trans (by
      simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) (H.2.trans hn))⟩
  have hi : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun H : {H : Subgroup (Equiv.Perm (Fin n)) // Group.rank H ≤ lowRankCutoff n} =>
      H.val) he)
  unfold fraction
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective f hi) (by positivity)

/-- A uniform subgroup of the symmetric group has order greater than
two to the power of the low-rank cutoff with probability tending to one. -/
theorem smallOrder_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => Nat.card H ≤ 2 ^ lowRankCutoff n)) atTop (𝓝 0) :=
  smallOrder_fraction_tendsto_of_eventually_le _ (.of_forall fun _ => le_rfl)

/-- The order of a uniformly sampled subgroup eventually exceeds each fixed
bound with probability tending to one. -/
theorem boundedOrder_fraction_tendsto_zero (B : ℕ) :
    Tendsto (fun n => fraction n (fun H => Nat.card H ≤ B)) atTop (𝓝 0) := by
  apply smallOrder_fraction_tendsto_of_eventually_le
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (2^20)] with n hn hlarge
  have hlog : Nat.log 2 n + 1 ≤ lowRankCutoff n := by
    rw [lowRankCutoff, Nat.le_div_iff_mul_le (by positivity)]
    calc
      _ = 64 * (Nat.log 2 n + 1)^2 := by ring
      _ ≤ 2000 * (Nat.log 2 n + 1)^2 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ n := log_square_le_of_large hlarge
  exact hn.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) hlog))

end Erdos1162
