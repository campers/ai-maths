module

public import SpectrumSevenQuestion
public import SpectrumGrowth

/-! A subinterval in which neither the previous nor the next number of jumps can work. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m n : ℕ} {θ : ℝ}


theorem choose_band (m : ℕ) : ∃ N : ℕ, band N m := by
  let i := ⌈1044*(414/95:ℝ)^m⌉₊
  refine ⟨6+8*(2*i+1),⟨i,rfl⟩,?_⟩
  have hl : 1044*(414/95:ℝ)^m ≤ i := Nat.le_ceil _
  have hu : (i:ℝ) < 1044*(414/95:ℝ)^m+1 := Nat.ceil_lt_add_one (by positivity)
  have he := one_le_pow₀ (show (1:ℝ) ≤ 414/95 by norm_num) (n:=m)
  unfold qOf
  push_cast
  constructor <;> linarith only [hl,hu,he]

theorem band_large (hb : AllRoots.window N m) (hm : 1 ≤ m) : 66822 ≤ N := by
  have hl := hb.1
  unfold qOf at hl
  have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 414/95 by norm_num) hm
  rw [pow_one] at ht
  exact_mod_cast (show (66822:ℝ) ≤ N by linarith only [ht,hl])

theorem exact_index (hb : AllRoots.window N m) (h : 66822 ≤ (N:ℝ))
    (H : Drive second (dim N) (cOf N) θ n) : n = m ∧ θ = 1 := by
  have hq := (large h).2.2
  have hv := time_lower (θ:=θ) (d:=dim N) ⟨H.lo.le,H.hi.le⟩
    (Ioc_subset_Icc_self H.fraction) n
  obtain ⟨hl,hu⟩ := hb
  rw [← ell_value] at hl hu
  have h₁ : second.ell^n ≤ qOf N := hv.trans (H.start.trans_eq hq)
  have h₂ : qOf N ≤ 2*second.ell^(n+1) := by
    rw [← hq,pow_succ']
    refine H.stop.trans ?_
    calc
      _ ≤ second.ell * (2*second.ell^n) :=
        mul_le_mul (factor_upper _) (time_upper H) (H.pp _).le ell_pos.le
      _ = _ := by ring
  have hn : n = m := by
    apply le_antisymm
    · by_contra! he
      have ht := pow_le_pow_right₀ ell_gt.le (show m+1 ≤ n from he)
      rw [pow_succ'] at ht
      have hf := mul_lt_mul_of_pos_right (show 3 < second.ell by rw [ell_value]; norm_num)
        (pow_pos ell_pos m)
      exact hf.not_ge (ht.trans (h₁.trans hu))
    by_contra! he
    exact hl.not_ge (h₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ell_gt.le (show n+1 ≤ m from he)) (by norm_num)))
  subst n
  refine ⟨rfl,?_⟩
  by_contra he
  have ht := H.stop
  rw [hq,Family.factor,ite_eq_right he,one_mul] at ht
  exact hl.not_ge (ht.trans (time_upper H))

theorem window_root (h : AllRoots.window N m) (hm : 1 ≤ m) :
    ∃ (c : ℚ) (s : ℝ), Root N m 587 1276 0 c s := by
  have hn := band_large h hm
  have hN : 66822 ≤ (N:ℝ) := by exact_mod_cast hn
  obtain ⟨n,θ,H⟩ := selected hN
  obtain ⟨rfl,rfl⟩ := exact_index h hN H
  obtain ⟨m,a,b,r,c,s,hr,he⟩ := from_drive hn H
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he rfl
  exact ⟨c,s,hr⟩

theorem band_root (h : band N m) (hm : 1 ≤ m) :
    ∃ (c : ℚ) (s : ℝ), Root N m 587 1276 0 c s := window_root h.2 hm

end Sumsets.Spectra.IntegerFamily
