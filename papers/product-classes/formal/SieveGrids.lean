module

public import CountBounds
public import SumsetCriterion
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Prime.Int

/-! Choosing a prime outside a bounded list and counting grid points. -/

public section
noncomputable section
open Set Filter
namespace Sumsets.Sieve

variable {P κ c l M : ℝ} {p b : ℕ}

@[expose] def Grid (p : ℕ) (c l : ℝ) : Set ℤ :=
  {m | |(m : ℝ)/p-c| ≤ l}

theorem grid_eq (hp : 0 < (p : ℝ)) (c l : ℝ) :
    Grid p c l = ↑(Finset.Icc ⌈(c-l)*p⌉ ⌊(c+l)*p⌋) := by
  ext m
  simp only [Grid,mem_ofPred_eq,abs_le,Finset.mem_coe,Finset.mem_Icc,
    Int.ceil_le,Int.le_floor]
  rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  ring_nf

theorem grid_count (hp : 0 < (p : ℝ)) (c : ℝ) (hl : 0 ≤ l) :
    Count (Grid p c l) (1+2*l*p) := by
  rw [grid_eq hp]
  refine ⟨_,Subset.rfl,?_⟩
  rw [Int.card_Icc]
  let x := ⌊(c+l)*p⌋+1-⌈(c-l)*p⌉
  change (x.toNat : ℝ) ≤ _
  rcases le_total x 0 with hx|hx
  · rw [Int.toNat_of_nonpos hx]
    push_cast
    positivity
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hx]
  unfold x
  push_cast
  linarith only [Int.floor_le ((c+l)*p),Int.le_ceil ((c-l)*p)]

theorem grid_escape (hp : 0 < (p : ℝ)) {S : Set ℤ} (hs : Count S M)
    (hg : M < 2*l*p-1) : ∃ m ∈ Grid p c l, m ∉ S := by
  by_contra! h
  obtain ⟨f,hf,hM⟩ := hs
  rw [grid_eq hp] at h
  have hh : Finset.Icc ⌈(c-l)*p⌉ ⌊(c+l)*p⌋ ⊆ f := fun m hm => hf (h m hm)
  have h₁ := (Nat.cast_le.mpr (Finset.card_le_card hh)).trans hM
  rw [Int.card_Icc] at h₁
  have h₂ := Int.cast_le (R := ℝ) |>.mpr (Int.self_le_toNat
    (⌊(c+l)*p⌋+1-⌈(c-l)*p⌉))
  push_cast at h₂
  linarith only [h₁,h₂,hg,Int.lt_floor_add_one ((c+l)*p),Int.ceil_lt_add_one ((c-l)*p)]

theorem prime_list (hP : 1 ≤ P) :
    ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℝ) ≤ 4*P := by
  have hm : 0 < (⌈P⌉₊ : ℝ) := by linarith [Nat.le_ceil P]
  have hn : 0 < ⌈P⌉₊ := by exact_mod_cast hm
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn.ne'
  refine ⟨q,hq,(Nat.le_ceil P).trans_lt (by exact_mod_cast hl),?_⟩
  have huh : (q : ℝ) ≤ 2 * (⌈P⌉₊ : ℝ) := by exact_mod_cast hu
  linarith only [huh,hP,Nat.ceil_lt_add_one (zero_le_one.trans hP)]

theorem prime_avoid_finset (hP : 1 ≤ P) (f : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℝ) ≤ 4^(f.card+1)*P ∧ p ∉ f := by
  induction f using Finset.strongInductionOn generalizing P with
  | _ f ih =>
    obtain ⟨p,hp,hg,hu⟩ := prime_list hP
    by_cases hf : p ∈ f
    · obtain ⟨q,hq,hq',hq'',hn⟩ := ih (f.erase p) (Finset.erase_ssubset hf) (hP.trans hg.le)
      refine ⟨q,hq,hg.trans hq',?_,?_⟩
      · rw [Finset.card_erase_add_one hf] at hq''
        rw [pow_succ,mul_assoc]
        exact hq''.trans (mul_le_mul_of_nonneg_left hu (by positivity))
      · intro h
        exact hn (Finset.mem_erase.mpr ⟨by intro e; subst q; exact hq'.false,h⟩)
    refine ⟨p,hp,hg,hu.trans ?_,hf⟩
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hP)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (show 1 ≤ f.card+1 by omega)

theorem prime_avoid {S : Set ℕ} (hP : 1 ≤ P) (hs : Count S M) :
    ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℝ) ≤ 4^(⌈M⌉₊+1)*P ∧ p ∉ S := by
  obtain ⟨f,hf,hm⟩ := hs
  obtain ⟨p,hp,hg,hu,hn⟩ := prime_avoid_finset hP f
  have hh : f.card ≤ ⌈M⌉₊ := by exact_mod_cast hm.trans (Nat.le_ceil M)
  refine ⟨p,hp,hg,hu.trans ?_,fun h => hn (hf h)⟩
  gcongr
  norm_num

theorem prime_divisors (hP : 1 < P) (hb : 0 < b) (h : (b : ℝ) ≤ P^κ) :
    Count {p : ℕ | p.Prime ∧ P < p ∧ p ∣ b} κ := by
  let f := b.primeFactors.filter fun p : ℕ => P < (p:ℝ)
  refine ⟨f,?_,?_⟩
  · rintro p ⟨hp,hg,hd⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hb.ne'⟩,hg⟩
  have hf : (∏ i ∈ f, i) ∣ b :=
    (Finset.prod_dvd_prod_of_subset f b.primeFactors (fun x => x) (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd b)
  have h₁ : P^f.card ≤ ∏ p ∈ f, (p : ℝ) := by
    have h₁ := Finset.pow_card_le_prod f (fun i => i) ⌈P⌉₊
      (fun _ hp => Nat.ceil_le.mpr (Finset.mem_filter.mp hp).2.le)
    rw [← Nat.cast_prod]
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ P) (Nat.le_ceil P) f.card).trans
      (by exact_mod_cast h₁)
  rw [← Nat.cast_prod] at h₁
  apply (Real.rpow_le_rpow_left_iff hP).mp
  rw [Real.rpow_natCast]
  exact h₁.trans (le_trans (by exact_mod_cast Nat.le_of_dvd hb hf) h)

theorem grid_unique {m n : ℤ} (hm : m ∈ Grid p c l) (hn : n ∈ Grid p c l)
    (hl : 2*l < 1) (hp : 0 < (p : ℝ)) (he : (p : ℤ) ∣ m-n) : m=n := by
  have hh : |(m:ℝ)/p-(n:ℝ)/p| < 1 := by
    have hn' : |(n:ℝ)/p-c| ≤ l := hn
    rw [abs_sub_comm] at hn'
    exact (abs_sub_le _ c _).trans_lt ((add_le_add (show |(m:ℝ)/p-c| ≤ l from hm)
      hn').trans_lt (by linarith))
  rw [← sub_div,abs_div,abs_of_pos hp,div_lt_one hp] at hh
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
  have h : ((m-n).natAbs : ℝ) < p := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    exact hh
  simpa using (show (m-n).natAbs < p by exact_mod_cast h)

@[expose] def Fibre (p : ℕ) (c l w : ℝ) : Set ℤ :=
  {m | m ∈ Grid p c l ∧ ∃ (b : ℕ) (a : ℤ), 0 < b ∧ ¬p ∣ b ∧ w = m+p*(a : ℝ)/b}

theorem fibre_count {w : ℝ} (hl : 2*l < 1) (hp : p.Prime) : Count (Fibre p c l w) 1 := by
  have hh : (Fibre p c l w).Subsingleton := by
    rintro m ⟨hm,b,a,hb,hn,h⟩ n ⟨hn',d,e,hd,hn₂,h'⟩
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hv : ((m:ℝ)-n)*b*d = p*((e:ℝ)*b-a*d) := by
      have := h.symm.trans h'
      field_simp at this
      linarith only [this]
    have hdiv : (p : ℤ) ∣ (m-n)*b*d :=
      ⟨e*b-a*d,by exact_mod_cast hv⟩
    have hpr := Nat.prime_iff_prime_int.mp hp
    have hdiv' := (hpr.dvd_or_dvd hdiv).resolve_right (fun h => hn₂ (Int.ofNat_dvd.mp h))
    exact grid_unique hm hn' hl hp'
      ((hpr.dvd_or_dvd hdiv').resolve_right (fun h => hn (Int.ofNat_dvd.mp h)))
  rcases (Fibre p c l w).eq_empty_or_nonempty with h|⟨m,hm⟩
  · rw [h]
    exact Count.empty zero_le_one
  exact ⟨{m},fun _ hx => Finset.mem_singleton.mpr (hh hx hm),by simp⟩

end Sumsets.Sieve
