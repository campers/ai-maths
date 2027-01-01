module

public import SpectrumBinaryQuotient
public import SpectrumSevenQuestion

/-! A factor of degree at least 2n−2 on all seven residue classes for both branches. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ} {p q r d : ℚ}

/-- The three cases for the norm of 4c. -/
@[expose] def Cases (d : ℚ) := Close (d:A) 1 ∨ Good d ∨ Close (4*(d:A)) 1

theorem cases_of_seven {N : ℕ} (hn : 66822 ≤ N) (hs : AllRoots.seven N) :
    Cases (36/((N:ℚ)-6)) := by
  obtain ⟨h₁,h₂⟩ := hs
  have heu : (∃ i : ℕ, N = 6+4*(2*i+1)) ∨
      (∃ i : ℕ, N = 6+8*(2*i+1)) ∨ (∃ i : ℕ, N = 6+16*(2*i+1)) := by
    by_cases he : N = 6+4*(2*((N-6)/8)+1)
    · exact Or.inl ⟨_,he⟩
    by_cases he' : N = 6+8*(2*((N-6)/16)+1)
    · exact Or.inr (Or.inl ⟨_,he'⟩)
    exact Or.inr (Or.inr ⟨(N-6)/32,by omega⟩)
  have h9 := unit 4
  norm_num at h9
  rcases heu with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · left
    apply rational_unit
    push_cast
    rw [add_sub_cancel_left,norm_div,norm_mul,unit,mul_one,show (36:A) = 4*9 by norm_num,
      norm_mul,h9,mul_one,div_self (norm_ne_zero_iff.mpr (by norm_num))]
  · right;left
    push_cast
    rw [add_sub_cancel_left]
    exact progression i
  right;right
  rw [← Rat.cast_ofNat (α:=A) (n:=4),← Rat.cast_mul]
  apply rational_unit
  push_cast
  rw [add_sub_cancel_left,← mul_div_assoc,norm_div,norm_mul (16:A),unit,mul_one,
    show (4:A)*36 = 16*9 by norm_num,norm_mul,h9,mul_one,
    div_self (norm_ne_zero_iff.mpr (by norm_num))]

theorem Cases.bound (h : Cases d) : ‖4*(d:A)‖ ≤ 1 := by
  rcases h with e|e|e
  · rw [norm_mul,e.eq,norm_one,mul_one]
    simpa using nat_le 4
  · rw [e.constant];norm_num
  rw [e.eq,norm_one]

theorem Cases.lower (h : Cases d) (hv : Radius z m) (hz : IsIntegral ℚ z)
    (hx : x ∈ ℚ⟮z⟯) (he : (15-z)*x^2+(6-2*z-4*d)*x+4*d = 0) :
    2*(2*m-1) ≤ (minpoly ℚ z).natDegree := by
  rcases h with e|e|e
  · exact hv.twice (unit_quadratic hv.lt e he) hz (div_mem hx (ofNat_mem _ 2))
  · exact hv.middle_degree e hz hx he
  exact hv.twice (high_quadratic hv.lt e he) hz hx

theorem large_factors : AllRoots.LargeFactors := by
  intro k N hk hn hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  dsimp only
  rw [pow_succ']
  intro p q r hb
  have h := cases_of_seven hn hs
  obtain ⟨z,hv,he,hz,hj⟩ := both_roots hb h.bound
  obtain ⟨x,hx,ht⟩ := quotient he hj
  exact ⟨_,minpoly.irreducible hz,minpoly.dvd ℚ z he,by
    rw [← Nat.mul_sub_one]
    exact h.lower hv hz hx ht⟩

end Sumsets.Spectra.IntegerFamily.Binary
