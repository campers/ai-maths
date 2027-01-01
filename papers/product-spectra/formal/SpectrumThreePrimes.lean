module

public import SpectrumElevenValue
public import SpectrumElevenRoot
public import SpectrumFiveLinear
public import SpectrumExactBands
public import SpectrumEveryBandQuestion

/-! The large factor at 2 and the reductions at 5 and 11 force full degree on every dyadic interval. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial

theorem all_irreducible {c : ℚ} {t : ℤ} {k : ℕ} (ht : (t:ℚ)*c=36)
    (hc : c ∈ Ioc (0:ℚ) (1/1856)) (h₂ : Binary.Good c)
    (h₅ : algebraMap ℤ F t = 3) (h₁₁ : algebraMap ℤ L t = 9)
    (hk : 1 ≤ k) : Irreducible (Binary.P c (2^k)) := by
  by_cases he : admissible k
  · exact irreducible ht hc h₂ h₅ he
  have hm : 2 ≤ 2^k := (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) hk)
  apply test_primes ht hc h₂ hk
  intro A B e hl hu
  have h₁ := no_linear e (preserves ht hm hc h₅) (scalar_value h₅ hk)
  have h₂' := no_quadratic e (preserves11 ht hm hc h₁₁) (no_value11 h₁₁ hk he)
  omega

theorem uniform_degree {k N : ℕ} (hk : 1 ≤ k) (hN : progression N (2^k)) :
    exponent N = 2*2^k := by
  let j := N/880
  have he : N = 6+8*(2*(55*j+20)+1) := by
    have := hN.1
    unfold j
    omega
  have hb : band N (2^k) := ⟨⟨_,he⟩,hN.2⟩
  obtain ⟨c,s,H⟩ := band_root hb (pow_pos (by decide : (0:ℕ) < 2) k)
  have h₂ : Binary.Good c := by
    rw [H.input,he]
    push_cast
    rw [add_sub_cancel_left]
    simpa using Binary.progression (55*j+20)
  let t : ℤ := 880*j+328
  have ht : (t:ℚ)*c=36 := by
    have h : (t:ℚ)=(N:ℚ)-6 := by
      rw [he]
      unfold t
      push_cast
      ring
    have hn : (6:ℚ) < N := by have := H.large_N; exact_mod_cast (show 6 < N by omega)
    rw [h,H.input,mul_div_cancel₀ _ (sub_pos.mpr hn).ne']
  have h₅ : algebraMap ℤ F t = 3 := by
    rw [show t=880*j+328 from rfl,map_add,map_mul,map_ofNat,map_ofNat,
      show (880:F)=0 by decide,zero_mul,zero_add]
    decide
  have h₁₁ : algebraMap ℤ L t = 9 := by
    rw [show t=880*j+328 from rfl,map_add,map_mul,map_ofNat,map_ofNat,
      show (880:L)=0 by decide,zero_mul,zero_add]
    decide
  exact Distribution.degree_good H.large_N H.index H.branch H.input H.poly
    (all_irreducible ht H.cap h₂ h₅ h₁₁ hk)

theorem generate (m i : ℕ) (hi : (i:ℝ) ≤ 8*(414/95:ℝ)^m) :
    progression (334+880*(⌈19*(414/95:ℝ)^m⌉₊+i)) m := by
  let j := ⌈19*(414/95:ℝ)^m⌉₊
  have hl : 19*(414/95:ℝ)^m ≤ j := Nat.le_ceil _
  have hu : (j:ℝ) < 19*(414/95:ℝ)^m+1 := Nat.ceil_lt_add_one (by positivity)
  have he := one_le_pow₀ (show (1:ℝ) ≤ 414/95 by norm_num) (n:=m)
  refine ⟨by omega,?_⟩
  unfold qOf
  push_cast
  constructor <;> linarith only [hi,hl,hu,he,Nat.cast_nonneg (α:=ℝ) i]

theorem every_band : EveryBand := ⟨fun _ _ => uniform_degree,generate⟩

end Sumsets.Spectra.IntegerFamily.Progression
