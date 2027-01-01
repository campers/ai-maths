module

public import SpectrumPrimeDirection

/-! Specialise a coprime rational pencil inside any specified open interval. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


theorem eventually_inside {t : ℚ} {l u : ℝ} (ht : (t:ℝ) ∈ Ioo l u) (b : ℚ) :
    ∀ᶠ p : ℕ in atTop, (p:ℚ)-b ≠ 0 ∧ ((t-1/((p:ℚ)-b):ℚ):ℝ) ∈ Ioo l u := by
  have hf : Tendsto (fun p : ℕ => (p:ℝ)-(b:ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (a+(b:ℝ)))] with p hp
    exact le_sub_iff_add_le.mpr hp
  have h : Tendsto (fun p : ℕ => ((t-1/((p:ℚ)-b):ℚ):ℝ)) atTop (𝓝 (t:ℝ)) := by
    simpa [one_div,Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hf).const_sub (t:ℝ))
  filter_upwards [hf.eventually (eventually_gt_atTop (0:ℝ)),h.eventually (isOpen_Ioo.mem_nhds ht)]
    with p hp hw
  exact ⟨ne_of_gt (by exact_mod_cast (show (0:ℝ) < p-(b:ℝ) from hp)),hw⟩

theorem rearrange (U V : ℚ[X]) (p t b : ℚ) (hp : p-b ≠ 0) :
    C p*(U-C t*V)+(V-C b*(U-C t*V)) =
      (U-C (t-1/(p-b))*V)*C (p-b) := by
  have he : C (1/(p-b)) * C (p-b) = 1 := by rw [← map_mul,div_mul_cancel₀ _ hp,map_one]
  rw [map_sub C t, map_sub C p b]
  rw [map_sub C p b] at he
  linear_combination -V * he

theorem dense : Dense := by
  intro U V hc hv hn l u hl
  obtain ⟨t,ht,hg⟩ := choose_base (U:=U) hv hl
  obtain ⟨b,hb⟩ := cancel_top ((le_max_right _ _).trans_eq hg.symm) (hn.trans_eq hg.symm)
  have h₁ : IsCoprime (U-C t*V) V := by
    simpa only [neg_mul,sub_eq_add_neg] using hc.add_mul_right_left (-C t)
  have h₂ : IsCoprime (U-C t*V) (V-C b*(U-C t*V)) := by
    simpa only [neg_mul,sub_eq_add_neg] using h₁.add_mul_right_right (-C b)
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((prime_pencil hb h₂).and (eventually_inside ht b))
  obtain ⟨p,hp,ph⟩ := Nat.exists_infinite_primes m
  obtain ⟨h',he,hi⟩ := hm p hp
  obtain ⟨hir,hdeg⟩ := h' ph
  rw [rearrange U V p t b he] at hir hdeg
  rw [irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr he))] at hir
  rw [mul_comm,natDegree_C_mul he] at hdeg
  exact ⟨_,hi,hir,hdeg.trans hg⟩

end Sumsets.Spectra.Pencil
