module

public import TorsionStatement
public import CyclotomicAction

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace TorsionCount

variable {F : Type*} [Field F] {n : ℕ} {s : Finset F}

lemma torsion_ne_zero (s : Finset F) : torsionOrder s ≠ 0 :=
  lcm_ne_zero_iff.mpr fun _ h ↦ (mem_filter.mp h).2.2.2

lemma torsion_pair (hn : 1 < n) (hd : n ∣ torsionOrder s) : 2 ≤ s.card := by
  by_contra! h
  apply Nat.not_dvd_of_pos_of_lt Nat.one_pos hn
  apply hd.trans
  apply Finset.lcm_dvd
  rintro ⟨x,y⟩ hxy
  obtain ⟨hh,hx,_,_⟩ := mem_filter.mp hxy
  obtain ⟨hxs,hys⟩ := mem_product.mp hh
  have he : x = y := card_le_one.mp (Nat.le_of_lt_succ h) _ hxs _ hys
  change orderOf (x/y) ∣ 1
  subst y
  simp [div_self hx]

lemma prime_power_of_lcm {m : ℕ} (hp : IsPrimePow m) (hd : m ∣ torsionOrder s) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ 0 ∧ y ≠ 0 ∧ ∃ l : ℕ, IsPrimitiveRoot ((x/y)^l) m := by
  obtain ⟨p,k,hpr,hk,rfl⟩ := hp
  have hprime := Nat.prime_iff.mpr hpr
  have hle := (hprime.pow_dvd_iff_le_factorization (torsion_ne_zero s)).mp hd
  have hn : ∀ u ∈ pairs s, orderOf (u.1/u.2) ≠ 0 :=
    fun _ h ↦ (mem_filter.mp h).2.2.2
  rw [torsionOrder, Finset.factorization_lcm hn] at hle
  obtain ⟨⟨x,y⟩, hxy, hlt⟩ := Finset.lt_sup_iff.mp ((Nat.sub_lt hk Nat.one_pos).trans_le hle)
  obtain ⟨hh,hx,hy,ho⟩ := mem_filter.mp hxy
  obtain ⟨hxs,hys⟩ := mem_product.mp hh
  have hdiv : p^k ∣ orderOf (x/y) := by
    rw [hprime.pow_dvd_iff_le_factorization ho]
    change k-1 < (orderOf (x/y)).factorization p at hlt
    change k ≤ (orderOf (x/y)).factorization p
    omega
  obtain ⟨l,hl⟩ := hdiv
  exact ⟨x,hxs,y,hys,hx,hy,l,IsPrimitiveRoot.pow (Nat.pos_of_ne_zero ho)
    (IsPrimitiveRoot.orderOf _) (hl.trans (mul_comm _ _))⟩

/-- A convenient set of pairwise coprime coordinates for the sum of totients. -/
def factor (n : ℕ) (i : primes n) : ℕ := i.val ^ n.factorization i.val

lemma factor_prime (i : primes n) : Nat.Prime i.val :=
  (Nat.mem_primeFactors.mp (mem_filter.mp i.property).1).1

lemma factor_large (i : primes n) : 2 < factor n i := (mem_filter.mp i.property).2

lemma factor_prime_power (i : primes n) : IsPrimePow (factor n i) := by
  refine ⟨_,_, Nat.prime_iff.mp (factor_prime i), ?_, rfl⟩
  by_contra! h
  have := factor_large i
  simp [factor, Nat.eq_zero_of_le_zero h] at this

lemma factor_dvd (i : primes n) : factor n i ∣ n := by
  have h := (Nat.mem_primeFactors.mp (mem_filter.mp i.property).1).2.2
  exact ((factor_prime i).pow_dvd_iff_le_factorization h).mpr le_rfl

lemma factor_coprime (n : ℕ) :
    Pairwise fun i j : primes n ↦ (factor n i).Coprime (factor n j) := by
  intro i j h
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (factor_prime i) (factor_prime j)).mpr
    (fun he ↦ h (Subtype.ext he)))

lemma weight_eq (n : ℕ) : weight n = ∑ i : primes n, (factor n i).totient :=
  sum_subtype (primes n) (fun _ ↦ Iff.rfl) (fun p ↦ (p^n.factorization p).totient)

lemma factorization_slots (hn : n ≠ 0) :
    n = (∏ i, TorsionCount.factor n i) ∨
    (n = 2 * ∏ i, TorsionCount.factor n i) ∧ ∀ i, Odd (TorsionCount.factor n i) := by
  let f (p : ℕ) := p^n.factorization p
  let s := n.primeFactors.filter (fun p ↦ ¬ 2 < f p)
  have he : (∏ i, TorsionCount.factor n i) * (∏ p ∈ s, f p) = n := by
    have h : ∏ p ∈ primes n, f p = ∏ i, TorsionCount.factor n i :=
      prod_subtype (primes n) (fun _ ↦ Iff.rfl) f
    rw [← h]
    exact (prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ 2 < f p) f).trans
      (Nat.prod_primeFactors_pow_factorization hn).symm
  have hs (p : ℕ) (hp : p ∈ s) : p = 2 ∧ f p = 2 := by
    obtain ⟨hm,hle⟩ := mem_filter.mp hp
    obtain ⟨hpr, hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hpow : p ≤ f p := le_self_pow₀ hpr.pos (hpr.factorization_pos_of_dvd hn hd).ne'
    have := hpr.two_le
    omega
  by_cases hem : s = ∅
  · left
    simpa [hem] using he.symm
  obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp hem
  obtain ⟨rfl,h2⟩ := hs p hp
  have hsingle : s = {2} := by
    ext p
    simp only [mem_singleton]
    exact ⟨fun h ↦ (hs p h).1, fun h ↦ h ▸ hp⟩
  rw [hsingle,prod_singleton,h2,mul_comm] at he
  refine Or.inr ⟨he.symm, fun i ↦ ?_⟩
  have hne : i.val ≠ 2 := by
    intro h
    have hgt : 2 < f i.val := factor_large i
    rw [h,h2] at hgt
    exact lt_irrefl _ hgt
  exact ((factor_prime i).odd_of_ne_two hne).pow

end TorsionCount
