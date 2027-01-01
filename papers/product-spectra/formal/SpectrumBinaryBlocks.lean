module

public import SpectrumBinaryQuadratic

/-! Two independent columns for each fractional part of a valuation. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ}

theorem no_sum (hx : ‖x‖^n = 1/2) (f : Fin n → A)
    (g : Fin n → ℚ) (h : ∀ i, ‖f i‖ = ‖(g i:A)*x^i.val‖)
    (hs : ∑ i, f i = 0) (j : Fin n) : f j = 0 := by
  by_contra hj
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun a => ‖f a‖) ⟨j,Finset.mem_univ _⟩
  have hp : 0 < ‖f i‖ := (norm_pos_iff.mpr hj).trans_le (hmax j (Finset.mem_univ _))
  have hn : g i ≠ 0 := by intro he; simp [h i,he] at hp
  have hm : ∀ a ∈ Finset.univ, a ≠ i → ‖f a‖ < ‖f i‖ := by
    intro a ha he
    apply (hmax a ha).lt_of_ne
    intro hd
    have hg : g a ≠ 0 := by
      intro he'
      rw [← hd,h a,he'] at hp
      simp at hp
    rw [h a,h i] at hd
    exact he (distinct hg hn hx hd)
  have he := ultra.apply_sum_eq_of_lt f norm_neg hi hm
  rw [hs,norm_zero] at he
  exact hp.ne he

theorem Outside.blocks (hy : Outside y) (hx : ‖x‖^n = 1/2) (f g : Fin n → ℚ)
    (hs : ∑ i, ((f i:A)+(g i:A)*y)*x^i.val = 0) (j : Fin n) :
    f j = 0 ∧ g j = 0 := by
  let r (i : Fin n) := if ‖(f i:A)‖ ≤ ‖(g i:A)‖ then g i else f i
  have he (i : Fin n) : ‖((f i:A)+(g i:A)*y)*x^i.val‖ = ‖(r i:A)*x^i.val‖ := by
    rw [norm_mul,norm_mul,hy.norm_pair]
    unfold r
    split_ifs with hu
    · rw [max_eq_right hu]
    rw [max_eq_left (le_of_not_ge hu)]
  have hf := no_sum hx _ r he hs j
  have hz : x ≠ 0 := by
    rintro rfl
    have hn : n ≠ 0 := by have := j.isLt; omega
    simp [hn] at hx
  have ht := (mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ hz)
  have hu := hy.norm_pair (f j) (g j)
  rw [ht,norm_zero] at hu
  have h₁ := (le_max_left _ _).trans hu.ge
  have h₂ := (le_max_right _ _).trans hu.ge
  exact ⟨by exact_mod_cast norm_le_zero_iff.mp h₁,by exact_mod_cast norm_le_zero_iff.mp h₂⟩

theorem Outside.independent (hy : Outside y) (hx : ‖x‖^n = 1/2) :
    LinearIndependent ℚ (fun i : Fin n × Fin 2 => ![1,y] i.2*x^i.1.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  rw [Fintype.sum_prod_type] at hg
  have hs : ∑ i : Fin n, ((g (i,0):A)+(g (i,1):A)*y)*x^i.val = 0 := by
    simpa [Fin.sum_univ_succ,Algebra.smul_def,add_mul,mul_assoc] using hg
  obtain ⟨i,j⟩ := j
  have h := hy.blocks hx (fun a => g (a,0)) (fun a => g (a,1)) hs i
  fin_cases j
  · exact h.1
  exact h.2

end Sumsets.Spectra.IntegerFamily.Binary
