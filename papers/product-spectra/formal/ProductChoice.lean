module

public import ProductSmall

/-! Combining the two denominator ranges and the two coordinates. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {P z r R U ν F G t t' D c l L M : ℝ}

/-- Bounds on both the direct and the reciprocal slope. -/
structure Control (z D : ℝ) : Prop where
  one : 1 ≤ D
  hi : |z| ≤ D
  lo : 1 ≤ D*|z|

theorem Control.ne (h : Control z D) : z ≠ 0 := by
  intro h₀
  have := h.lo
  norm_num [h₀] at this

theorem Control.inv (h : Control z D) : Control z⁻¹ D := by
  have hz := abs_pos.mpr h.ne
  refine ⟨h.one,?_,?_⟩
  · rw [abs_inv,← one_div,div_le_iff₀ hz]
    exact h.lo
  · rw [abs_inv,← div_eq_mul_inv,one_le_div hz]
    exact h.hi

theorem Control.id (h : Control z D) : Control 1 D := by
  exact ⟨h.one,by simpa using h.one,by simpa using h.one⟩

@[expose] def Risk (z P c l R L ν F : ℝ) : Set Candidate :=
  {i | i ∈ Region P c l ∧ ∃ (b : ℕ) (a : ℤ), L ≤ b ∧ (b:ℝ) ≤ P^(ν/F) ∧
    |z*((i.2:ℝ)/i.1)-(a:ℝ)/b| ≤ 1/(b:ℝ)^R + 1/P^ν}

theorem risk_split (hf : 2 < F) (hr : F < R) (hL : 1 ≤ L) (hp : 1 < P)
    (hv : 1 ≤ ν) :
    Risk z P c l R L ν F ⊆ Hit z P c l R L (P^R⁻¹) ∪ Hit z P c l F (P^R⁻¹) (P^(ν/F)) := by
  have hp' := zero_lt_one.trans hp
  have hf' : 0 < F := by linarith
  rintro i ⟨hm,b,a,hb,hu,ha⟩
  have hb₁ := hL.trans hb
  have hb' := zero_lt_one.trans_le hb₁
  rcases le_total (b:ℝ) (P^R⁻¹) with h|h
  · refine Or.inl ⟨hm,b,a,hb,h,ha.trans ?_⟩
    have h₁ := Real.rpow_le_rpow hb'.le h (by linarith : 0 ≤ R)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hp.le hv
    rw [Real.rpow_inv_rpow hp'.le (by linarith : R ≠ 0)] at h₁
    rw [Real.rpow_one] at h₂
    rw [show (2:ℝ)/(b:ℝ)^R = 1/(b:ℝ)^R+1/(b:ℝ)^R by ring]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (h₁.trans h₂))
  · refine Or.inr ⟨hm,b,a,h,hu,ha.trans ?_⟩
    have h₁ := Real.rpow_le_rpow_of_exponent_le hb₁ hr.le
    have h₂ := Real.rpow_le_rpow hb'.le hu hf'.le
    rw [← Real.rpow_mul hp'.le,div_mul_cancel₀ _ hf'.ne'] at h₂
    rw [show (2:ℝ)/(b:ℝ)^F = 1/(b:ℝ)^F+1/(b:ℝ)^F by ring]
    exact add_le_add (one_div_le_one_div_of_le (by positivity) h₁)
      (one_div_le_one_div_of_le (by positivity) h₂)

theorem risk_budget (hz : Control z D) (hl : 0 < l) (hc : 2*l < |c|)
    (hp : Paid D (|z| *l) R L) (hv : 1 ≤ ν) (hf : 2 < F) (hr : F < R)
    (ht : 0 < t) (ht₁ : t < t') (ht₂ : t' < F) :
    ∀ᶠ P : ℝ in atTop, Miss z P (ν/t') t →
      Count (Risk z P c l R L ν F) (l*P^2/16) := by
  have hν := zero_lt_one.trans_le hv
  have h₁ := large_budget hf hr ht (ht₁.trans ht₂) (div_pos hν (by linarith : 0 < F))
    (div_lt_div_of_pos_left hν (ht.trans ht₁) ht₂) hl hc hz.ne
  filter_upwards [h₁,eventually_gt_atTop 1] with P hh hP hm
  have h₂ := small_budget (hf.trans hr) hl hz.ne hz.one hz.lo hz.hi hp
    (zero_lt_one.trans hP) c
  exact ((h₂.union (hh hm)).restrict (risk_split hf hr hp.1 hP hv)).up (by linarith)

theorem select (h : z ∉ Obstruction r ν) (hz : Control z D) (hl : 0 < l)
    (hc : 2*l < |c|) (hs : Paid D l R L) (ho : Paid D (|z| *l) U M)
    (hv : 1 ≤ ν) (hr : 0 < r) (hf : 2 < F) (hf' : ν < F) (hf₁ : F < R)
    (hg : 2 < G) (hg' : r < G) (hg₁ : G < U) :
    ∃ᶠ P : ℝ in atTop, ∃ i ∈ Region P c l,
      i ∉ Risk 1 P c l R L ν F ∧ i ∉ Risk z P c l U M ν G := by
  obtain ⟨t₁,ht₁,ht₁'⟩ := exists_between hf'
  obtain ⟨t₂,ht₂,ht₂'⟩ := exists_between ht₁'
  obtain ⟨t₃,ht₃,ht₃'⟩ := exists_between hg'
  obtain ⟨t₄,ht₄,ht₄'⟩ := exists_between ht₃'
  have hν := zero_lt_one.trans_le hv
  have h₁ := risk_budget hz.id hl hc (by simpa using hs : Paid D (|(1:ℝ)| *l) R L)
    hv hf hf₁ (hν.trans ht₁) ht₂ ht₂'
  have h₂ := risk_budget hz hl hc ho hv hg hg₁ (hr.trans ht₃) ht₄ ht₄'
  have hh := scales h ht₃ ht₄ (hr.trans (ht₃.trans ht₄)) hν
  apply (hh.and_eventually (h₁.and (h₂.and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop (1/l)))))).mono
  rintro P ⟨hm,h₁',h₂',hP,hP'⟩
  have hm' : Miss 1 P (ν/t₂) t₁ := by
    intro hg
    have := (div_lt_one (by linarith : 0 < t₂)).mpr (ht₁.trans ht₂)
    exact (hg.not_ge this.le).elim
  have h₃ := (h₁' hm').union (h₂' hm)
  rw [show l*P^2/16+l*P^2/16=l*P^2/8 by ring] at h₃
  obtain ⟨i,hi,hi'⟩ := escape hP hl (by rw [mul_comm];exact (div_le_iff₀ hl).mp hP') h₃
  exact ⟨i,hi,not_or.mp hi'⟩

theorem safe_center {i : Candidate} {x : ℝ} (hi : i ∈ Region P c l)
    (hn : i ∉ Risk z P c l R L ν F)
    (hx : |z*x-z*((i.2:ℝ)/i.1)| ≤ 1/P^ν) : Safe (z*x) R L (P^(ν/F)) := by
  intro b a hb hu
  by_contra! he
  apply hn
  refine ⟨hi,b,a,hb,hu,?_⟩
  rw [abs_sub_comm] at hx
  rw [add_comm]
  exact (abs_sub_le _ (z*x) _).trans (add_le_add hx he)

end Sumsets.MulGrid
