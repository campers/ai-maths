module

public import SpectrumTwoPrimes
public import SpectrumDropTest

/-! All members of the progression have full degree on every specified interval. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial Sumsets.Spectra.IntegerFamily.Distribution

theorem degree {k N : ℕ} (hk : admissible k) (hN : selected N (2^k)) :
    exponent N = 2*2^k := by
  let j := N/80
  have he : N = 6+8*(2*(5*j)+1) := by
    have := hN.1
    unfold j
    omega
  have hb : band N (2^k) := ⟨⟨_,he⟩,hN.2⟩
  obtain ⟨c,s,H⟩ := band_root hb (pow_pos (by decide : (0:ℕ) < 2) k)
  have h₂ : Binary.Good c := by
    rw [H.input,he]
    push_cast
    rw [add_sub_cancel_left]
    simpa using Binary.progression (5*j)
  let t : ℤ := 80*j+8
  have ht : (t:ℚ)*c=36 := by
    have h : (t:ℚ)=(N:ℚ)-6 := by
      rw [he]
      unfold t
      push_cast
      ring
    have hn : (6:ℚ) < N := by have := H.large_N; exact_mod_cast (show 6 < N by omega)
    rw [h,H.input,mul_div_cancel₀ _ (sub_pos.mpr hn).ne']
  have h₅ : algebraMap ℤ F t = 3 := by
    rw [show t=80*j+8 from rfl,map_add,map_mul,map_ofNat,map_ofNat,
      show (80:F)=0 by decide,zero_mul,zero_add]
    decide
  exact degree_good H.large_N H.index H.branch H.input H.poly
    (irreducible ht H.cap h₂ h₅ hk)

theorem many (m i : ℕ) (hi : (i:ℝ) ≤ 100*(414/95:ℝ)^m) :
    selected (14+80*(⌈209*(414/95:ℝ)^m⌉₊+i)) m := by
  let j := ⌈209*(414/95:ℝ)^m⌉₊
  have hl : 209*(414/95:ℝ)^m ≤ j := Nat.le_ceil _
  have hu : (j:ℝ) < 209*(414/95:ℝ)^m+1 := Nat.ceil_lt_add_one (by positivity)
  have he := one_le_pow₀ (show (1:ℝ) ≤ 414/95 by norm_num) (n:=m)
  refine ⟨by omega,?_⟩
  unfold qOf
  push_cast
  constructor <;> linarith only [hi,hl,hu,he,Nat.cast_nonneg (α:=ℝ) i]

theorem exact_bands : ExactBands := ⟨fun _ _ => degree, many⟩

end Sumsets.Spectra.IntegerFamily.Progression
