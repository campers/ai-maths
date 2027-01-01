module

public import SpectrumFullBand
public import SpectrumBinaryFactor

/-! The selected root lies in the large factor once its degree is greater than two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s x y z : ℝ}

open Polynomial IntermediateField

theorem Root.change_degree (H : Root N m a b r c s) :
    exponent N = (minpoly ℚ (variableZ (dim N))).natDegree := by
  rw [exponent,← IntermediateField.adjoin.finrank H.integral.2,← base_eq H.rate,
    IntermediateField.adjoin.finrank H.integral.1]

theorem actual_factor (k : ℕ) (h : band N (2*2^k))
    (he : 2 < exponent N) : 2*(2*2^k-1) ≤ exponent N ∧ exponent N ≤ 2*(2*2^k) := by
  obtain ⟨c,u,H⟩ := band_root h (by
    have : 0 < (2:ℕ)^k := by positivity
    omega)
  have g : Binary.Good c := by
    obtain ⟨i,hi⟩ := h.1
    rw [H.input,hi]
    push_cast
    rw [add_sub_cancel_left]
    exact Binary.progression i
  obtain ⟨f,hi,hf,hl⟩ := g.large_factor k
  have hd : (Binary.P c (2*2^k)).natDegree = 2*(2*2^k) := degree_eq H.index H.cap H.branch
  have hp : Binary.P c (2*2^k) ≠ 0 :=
    ne_zero_of_natDegree_gt (n:=0) (by rw [hd]; positivity)
  refine ⟨?_,H.cap_degree.2⟩
  rw [H.change_degree] at he ⊢
  rw [Binary.transfer_large hp hi hf (by omega) H.poly he]
  exact hl

theorem band_size (h : band N m) (hm : 1 ≤ m) :
    m ≤ N ∧ m*Real.log (414/95) ≤ Real.log N ∧
      Real.log N ≤ 19+m*Real.log (414/95) := by
  obtain ⟨c,s,H⟩ := band_root h hm
  have h₁ : (m:ℝ) ≤ (N:ℝ) := by
    have hh := (le_of_lt (Nat.lt_two_pow_self (n:=m)))
    apply le_trans _ H.elapsed.1
    have ht := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show 2 ≤ second.ell by rw [ell_value]; norm_num) m
    exact le_trans (by exact_mod_cast hh) ht
  have hn : 0 < (N:ℝ) := by linarith only [h₁,show (1:ℝ) ≤ m by exact_mod_cast hm]
  have hu := Real.log_le_log hn H.elapsed.2
  rw [Real.log_mul (by norm_num) (pow_pos ell_pos _).ne',Real.log_pow,ell_value] at hu
  have hv := log_base_two (m:=19) (by norm_num : (0:ℝ) < 500000) (by norm_num)
  norm_num at hv
  exact ⟨by exact_mod_cast h₁,H.log_range.1,by linarith only [hu,hv]⟩

end Sumsets.Spectra.IntegerFamily
