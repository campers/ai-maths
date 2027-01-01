module

public import SpectrumBinaryBlocks

/-! The two-column independence bound in the field of a root. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ}

theorem Outside.degree_bound (hy : Outside y) (hz : IsIntegral ℚ z)
    (hr : x ∈ ℚ⟮z⟯) (hs : y ∈ ℚ⟮z⟯) (hx : ‖x‖^n = 1/2) :
    2*n ≤ (minpoly ℚ z).natDegree := by
  let := IntermediateField.adjoin.finiteDimensional hz
  let v (i : Fin n × Fin 2) : ℚ⟮z⟯ :=
    ![1,(⟨y,hs⟩ : ℚ⟮z⟯)] i.2*(⟨x,hr⟩ : ℚ⟮z⟯)^i.1.val
  have hv : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (ℚ⟮z⟯).val.toLinearMap
    have he : (ℚ⟮z⟯).val.toLinearMap ∘ v =
        fun i : Fin n × Fin 2 => ![1,y] i.2*x^i.1.val := by
      ext ⟨i,j⟩
      fin_cases j <;> simp [v]
    rw [he]
    exact hy.independent hx
  simpa only [Fintype.card_prod,Fintype.card_fin,IntermediateField.adjoin.finrank hz,mul_comm n 2]
    using hv.fintype_card_le_finrank

theorem Radius.twice (h : Radius z m) (hy : Outside y) (hz : IsIntegral ℚ z)
    (hs : y ∈ ℚ⟮z⟯) : 2*(2*m-1) ≤ (minpoly ℚ z).natDegree := by
  have hm := h.size
  have hg : ‖z^2/2‖^(2*m-1) = 1/2 := by
    rw [norm_div,norm_pow,two,div_pow,← pow_mul,pow_mul',h.eq,← pow_mul',div_eq_iff (by positivity),
      ← pow_succ' (1/2:ℝ),show 2*m-1+1 = 2*m by omega]
  exact hy.degree_bound hz (div_mem (pow_mem (mem_adjoin_simple_self ℚ z) 2)
    (ofNat_mem _ 2)) hs hg

end Sumsets.Spectra.IntegerFamily.Binary
