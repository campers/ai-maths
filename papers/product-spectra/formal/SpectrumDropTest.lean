module

public import SpectrumSpecialize
public import SpectrumNearSharp
public import SpectrumException

/-! Any drop, including the rational example, is a failed specialisation for one branch at an admissible index. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

theorem drop_of_degree_one {N : ℕ} (hn : 66822 ≤ N) (he : exponent N = 1) : drops N := by
  obtain ⟨m,a,b,r,hm,hb,hl,hu,_,hz,_⟩ := upper N hn
  exact ⟨hn,m,a,b,r,hm,hb,hl,hu,hz,by omega⟩

theorem rational_drop : drops 152772 := by
  apply drop_of_degree_one (by decide)
  rw [exponent,dim,fibre,Nat.cast_ofNat]
  exact exception.2.2.1

theorem degree_good {N m : ℕ} {a b r c : ℚ} (hn : 66822 ≤ N) (hm : 1 ≤ m)
    (hb : branches a b r c m) (hc : c = 36/((N:ℚ)-6))
    (hz : aeval (variableZ (dim N)) (equation a b r c m) = 0)
    (hi : Irreducible (equation a b r c m)) : exponent N = 2*m := by
  obtain ⟨n,a',b',r',c',s,H⟩ := build_root hn
  have hs := H.cap
  rw [H.input,← hc] at hs
  rw [H.change_degree,← minpoly.eq_of_irreducible hi hz,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),degree_eq hm hs hb]

theorem drop_failed {N : ℕ} (h : drops N) :
    ∃ (i : Bool) (m : ℕ), 1 ≤ m ∧ (414/95:ℝ)^m ≤ N ∧
      (N:ℝ) ≤ 500000*(414/95:ℝ)^m ∧ ¬good (family i m) ((N-6:ℕ):ℤ) := by
  obtain ⟨hn,m,a,b,r,hm,hb,hl,hu,hz,he⟩ := h
  have hn' : (6:ℚ) < N := by exact_mod_cast (show 6 < N by omega)
  have ht : (((N-6:ℕ):ℤ):ℚ)*(36/((N:ℚ)-6))=36 := by
    rw [Int.cast_natCast,Nat.cast_sub (by omega),Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (sub_pos.mpr hn').ne'
  obtain ⟨i,u,hu',hs⟩ := branch_spec ht hb
  refine ⟨i,m,hm,hl,hu,?_⟩
  rintro ⟨_,hi⟩
  rw [hs,irreducible_mul_iff] at hi
  have hk : IsUnit (C u) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu')
  exact he (degree_good hn hm hb rfl hz (hi.resolve_left (fun hh => hh.1.not_isUnit hk)).1)

end Sumsets.Spectra.IntegerFamily.Distribution
