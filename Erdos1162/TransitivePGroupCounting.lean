module

public import Erdos1162.PermutationSylow
public import Erdos1162.TransitiveSubgroupCount
public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent
import Mathlib.Data.SetLike.Fintype

/-!
# Counting transitive prime-power groups of bounded rank

`IsPrimePowerGroup G` says that `G` is a `p`-group for some prime `p`.
`card_transitive_pgroups_of_rank_le`: for `n ≥ 2`, at most `n! 2^(n d)` transitive subgroups of
`S_n` are prime-power groups of rank at most `d`, since they all have the same prime and are counted
by their generators inside Sylow subgroups.
-/

@[expose] public section

namespace Erdos1162

/-- The group is a prime-power group, with its prime allowed to depend on the subgroup. -/
def IsPrimePowerGroup (G : Type*) [Group G] : Prop := ∃ p : ℕ, p.Prime ∧ IsPGroup p G

/-- All transitive prime-power groups in a fixed nontrivial degree have the same prime.
Their bounded-rank part is counted by the possible generators in each Sylow subgroup. -/
theorem card_transitive_pgroups_of_rank_le (n d : ℕ) (hn : 2 ≤ n) :
    Nat.card {H : transitiveSubgroups n // IsPrimePowerGroup H.val ∧ Group.rank H.val ≤ d} ≤
      n.factorial * 2 ^ (n * d) := by
  classical
  let G := Equiv.Perm (Fin n)
  let p := n.minFac
  let : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  let A := {H : transitiveSubgroups n // IsPrimePowerGroup H.val ∧ Group.rank H.val ≤ d}
  have hasSylow (x : A) : ∃ Q : Sylow p G, x.val.val ≤ Q := by
    obtain ⟨q, hq, hG⟩ := x.property.1
    have heq := prime_eq_minFac_of_transitive_pgroup hn hq x.val.val x.val.property hG
    rw [heq] at hG
    exact hG.exists_le_sylow
  let code (x : A) : Σ Q : Sylow p G, {H : Subgroup G // H ≤ Q ∧ Group.rank H ≤ d} :=
    ⟨(hasSylow x).choose, x.val.val, (hasSylow x).choose_spec, x.property.2⟩
  have hcode : Function.Injective code := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z => z.2.val) h))
  calc
    _ ≤ Nat.card (Σ Q : Sylow p G, {H : Subgroup G // H ≤ Q ∧ Group.rank H ≤ d}) :=
      Nat.card_le_card_of_injective code hcode
    _ ≤ ∑ _ : Sylow p G, 2 ^ (n * d) := by
      rw [Nat.card_sigma]
      apply Finset.sum_le_sum
      intro Q _
      have hc := card_subgroup_le_rank_le_le_pow (Q : Subgroup G) d
      rw [pow_mul]
      exact hc.trans (Nat.pow_le_pow_left (card_permutation_sylow_le_two_pow n p Q) d)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (card_permutation_sylows_le_factorial n p)

end Erdos1162
