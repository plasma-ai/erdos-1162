module

public import Erdos1162.NormalGenerationNumber
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Abelian quotients through normal generation and kernels

If `N` is normal in `G` and `x^p = 1` for every `x ∈ N` and a fixed prime `p`,
`card_abelian_image_le_pow_normalGen` bounds the image order of `N` under any homomorphism to a
finite abelian group by `p^(normalGenerationNumber N)`. For a surjection `β : G → T`,
`card_abelian_quotient_le_mul_of_kernel` bounds a finite abelian quotient `A` of `G` by `k · t` if
`k` bounds the order of the kernel image in `A` and `t` bounds all finite abelian quotient orders of
`T`.
-/

public section

set_option autoImplicit false

namespace Erdos1162

/-- An exponent-`p` normal subgroup contributes at most `p` to the power of its
ambient normal generator number to an abelian quotient. -/
theorem card_abelian_image_le_pow_normalGen {G A : Type}
    [Group G] [Finite G] [CommGroup A] [Finite A] (f : G →* A) (N : Subgroup G) [N.Normal]
    (p : ℕ) [Fact p.Prime] (hpow : ∀ k : N, (k : G) ^ p = 1) :
    Nat.card (N.map f) ≤ p ^ normalGenerationNumber N := by
  classical
  let B := N.map f
  have hBpow (x : B) : x ^ p = 1 := by
    obtain ⟨k, rfl⟩ := f.subgroupMap_surjective N x
    apply Subtype.ext
    change f (k : G) ^ p = 1
    rw [← map_pow, hpow k, map_one]
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  have hmod (b : B) (n : ℕ) : b ^ (n % p) = b ^ n := by
    have hdvd : orderOf b ∣ p := orderOf_dvd_iff_pow_eq_one.mpr (hBpow b)
    rw [← pow_mod_orderOf b (n % p), Nat.mod_mod_of_dvd n hdvd, pow_mod_orderOf]
  obtain ⟨x, hx⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N) le_rfl
  have hxN (i : Fin (normalGenerationNumber N)) : x i ∈ N :=
    hx ▸ Subgroup.subset_normalClosure (Set.mem_range_self i)
  let v (i : Fin (normalGenerationNumber N)) : B := f.subgroupMap N ⟨x i, hxN i⟩
  let ψ : Multiplicative (Fin (normalGenerationNumber N) → ZMod p) →* B :=
    { toFun := fun a => ∏ i, v i ^ (a.toAdd i).val
      map_one' := by
        change (∏ i, v i ^ (0 : ZMod p).val) = 1
        simp
      map_mul' := by
        intro a b
        change (∏ i, v i ^ (a.toAdd i + b.toAdd i).val) =
          (∏ i, v i ^ (a.toAdd i).val) * (∏ i, v i ^ (b.toAdd i).val)
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [ZMod.val_add, hmod, pow_add] }
  have hv (i : Fin (normalGenerationNumber N)) : v i ∈ ψ.range := by
    let e : Fin (normalGenerationNumber N) → ZMod p := Pi.single i 1
    refine ⟨Multiplicative.ofAdd e, ?_⟩
    change (∏ j, v j ^ (e j).val) = v i
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hji => by simp [e, Pi.single_eq_of_ne hji])]
    simp [e, ZMod.val_one'' hp.ne_one]
  have hN : N ≤ (ψ.range.map B.subtype).comap f := by
    refine hx.ge.trans (Subgroup.normalClosure_le_normal ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hv i, rfl⟩
  have hψ : Function.Surjective ψ := by
    intro b
    obtain ⟨k, rfl⟩ := f.subgroupMap_surjective N b
    obtain ⟨y, hy, he⟩ := hN k.property
    have he' : y = f.subgroupMap N k := Subtype.ext he
    exact he' ▸ hy
  have hcard := Nat.card_le_card_of_surjective ψ hψ
  change Nat.card B ≤ Nat.card (Fin (normalGenerationNumber N) → ZMod p) at hcard
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard

/-- Bound an abelian quotient using the image of the actual kernel and an
abelian quotient bound on the actual top. -/
theorem card_abelian_quotient_le_mul_of_kernel {G A T : Type}
    [Group G] [CommGroup A] [Finite A] [Group T]
    (f : G →* A) (hf : Function.Surjective f) (β : G →* T) (hβ : Function.Surjective β)
    {k t : ℕ} (hk : Nat.card (β.ker.map f) ≤ k)
    (ht : ∀ (B : Type) [CommGroup B] [Finite B], ∀ g : T →* B,
      Function.Surjective g → Nat.card B ≤ t) :
    Nat.card A ≤ k * t := by
  let K := β.ker.map f
  let q := (QuotientGroup.mk' K).comp f
  have hkill : β.ker ≤ q.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem f hx)
  let ψ := β.liftOfSurjective hβ ⟨q, hkill⟩
  have hψ : Function.Surjective ψ := by
    have hq : Function.Surjective q := (QuotientGroup.mk'_surjective K).comp hf
    intro b
    obtain ⟨a, rfl⟩ := hq b
    refine ⟨β a, ?_⟩
    exact β.liftOfRightInverse_comp_apply (Function.surjInv hβ)
      (Function.rightInverse_surjInv hβ) ⟨q, hkill⟩ a
  calc
    Nat.card A = Nat.card K * Nat.card (A ⧸ K) :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup K).trans (Nat.mul_comm _ _)
    _ ≤ k * t := Nat.mul_le_mul hk (ht (A ⧸ K) ψ hψ)

end Erdos1162
