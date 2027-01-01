module

public import SpectrumBudget

/-! The removed centres include every child admitting an additional strong rational. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Back Sumsets.Node Sumsets.MulGrid

variable {a X Y R B η z u v : ℝ} {q : ℚ} {c e : Node}

theorem narrow (h : z ∈ e.band 2) : |z-e.x| ≤ 1/(64*e.Q^2) := by
  simpa only [Real.rpow_two] using e.band_iff.mp h

theorem centre (e : Node) (hr : e.Q ≤ R) (h : |e.x-a| ≤ 2/X) :
    e.x ∈ Cover.Centres a X R :=
  ⟨h,e.p,e.q,e.pos,hr,rfl⟩

theorem gap_rat (q : ℚ) (e : Node) (hne : (q:ℝ) ≠ e.x) :
    1/((q.den:ℝ)*e.Q) ≤ |(q:ℝ)-e.x| := by
  rw [rep q,Node.x] at hne ⊢
  exact Cover.gap (pos q) e.positive hne

theorem half_gap (hz : z ∈ e.band 2) (hq : (q.den:ℝ) < e.Q) :
    1/(2*(q.den:ℝ)*e.Q) ≤ |z-(q:ℝ)| ∧ |e.x-(q:ℝ)| ≤ 2*|z-(q:ℝ)| := by
  have he : (q:ℝ) ≠ e.x := by
    obtain ⟨p,hp,hp'⟩ := primitive_den e
    intro h
    have hqp : q = p := by exact_mod_cast h.trans hp.symm
    exact hq.ne (hqp ▸ hp')
  have h₀ := pos q
  have h₁ := e.positive
  have h₂ : 1/(64*e.Q^2) ≤ 1/(2*(q.den:ℝ)*e.Q) := by
    field_simp
    linarith only [hq,h₁]
  have h₃ : 2*(1/(2*(q.den:ℝ)*e.Q)) = 1/((q.den:ℝ)*e.Q) := by field_simp
  have h₄ := gap_rat q e he
  have h₅ := abs_sub_le (q:ℝ) z e.x
  rw [abs_sub_comm (q:ℝ) z] at h₅
  rw [abs_sub_comm e.x]
  constructor <;> linarith only [h₂,h₃,h₄,h₅,narrow hz]

theorem near_parent (hQ : c.Q < e.Q) (hr : e.Q ≤ R)
    (hz : z ∈ e.band 2) (ha : |z-c.x| ≤ 1/(1000000000*X)) :
    e.x ∈ Cover.Centres c.x (1000000000*X) R := by
  obtain ⟨p,hp,hp'⟩ := primitive_den c
  have h := (half_gap (q := p) hz (hp'.trans_lt hQ)).2
  rw [hp] at h
  exact centre e hr (by linarith only [h,ha,show 2/(1000000000*X) =
    2*(1/(1000000000*X)) by ring])

theorem early (hh : Strong z q) (hp : c.Q ≤ (q.den:ℝ)) (hu : (q.den:ℝ) ≤ Y)
    (hz : |z-c.x| ≤ 1/(64*(c.Q*Y))) : (q:ℝ) = c.x ∧ (q.den:ℝ) = c.Q := by
  have h₀ := c.positive
  have h₁ := pos q
  have hY := h₁.trans_le hu
  have he : (q:ℝ) = c.x := by
    by_contra hn
    have hl : 1/(64*(q.den:ℝ)^2) ≤ 1/(4*((q.den:ℝ)*c.Q)) := by
      field_simp
      linarith only [hp,h₁]
    have hu' : 1/(64*(c.Q*Y)) ≤ 1/(4*((q.den:ℝ)*c.Q)) := by
      field_simp
      linarith only [hu,hY]
    have ht := abs_sub_le (q:ℝ) z c.x
    rw [abs_sub_comm (q:ℝ) z] at ht
    have he : 4*(1/(4*((q.den:ℝ)*c.Q))) = 1/((q.den:ℝ)*c.Q) := by field_simp
    linarith only [ht,hh.small,hz,hl,hu',gap_rat q c hn,he,
      show 0 < 1/((q.den:ℝ)*c.Q) by positivity]
  obtain ⟨p,hp,hp'⟩ := primitive_den c
  have hqp : q = p := by exact_mod_cast he.trans hp.symm
  exact ⟨he,hqp ▸ hp'⟩

theorem middle (hh : Strong z q) (hp : Y ≤ (q.den:ℝ)) (hu : (q.den:ℝ) < e.Q)
    (hY : 1 ≤ Y) (hr : e.Q ≤ R)
    (hx : 0 < X) (hw : X ≤ Y^2) (ha : |z-a| ≤ 1/(64*X))
    (hz : z ∈ e.band 2) {n : ℕ} (hn : R ≤ (2:ℝ)^n) :
    e.x ∈ bins a X R Y n := by
  have h₀ : 0 < Y := zero_lt_one.trans_le hY
  have h₁ := pos q
  have h₂ := e.positive
  have h₃ := h₂.trans_le hr
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div h₀).mpr hp)
    (by norm_num : (1:ℝ) < 2)
  have hd := (le_div_iff₀ h₀).mp hj
  have hl := (le_mul_of_one_le_right (by positivity) hY).trans hd
  have hlt : j < n := by
    by_contra! h
    exact hu.not_ge ((hr.trans (hn.trans (pow_le_pow_right₀ (by norm_num) h))).trans hl)
  let B := (2:ℝ)^j*Y
  have hB : 0 < B := by unfold B; positivity
  have hq : (q.den:ℝ) < 2*B := by
    rw [pow_succ'] at hj'
    simpa only [B,mul_assoc] using (div_lt_iff₀ h₀).mp hj'
  have hd' := allowance_pos j
  obtain ⟨hg,he⟩ := half_gap hz hu
  have hb : B ≤ 2*R*allowance j := by
    have h := hg.trans (hh j hl)
    field_simp at h
    linarith only [hd,h,mul_le_mul_of_nonneg_right hr hd'.le]
  refine mem_iUnion₂.mpr ⟨j,hlt,?_⟩
  rw [block,ite_eq_left hb]
  refine mem_iUnion₂.mpr ⟨(q:ℝ),⟨?_,q.num,q.den,q.den_pos,hq.le,rep q⟩,centre e hr ?_⟩
  · have hs : 1/(64*(q.den:ℝ)^2) ≤ 1/(64*X) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (hw.trans (pow_le_pow_left₀ h₀.le hp 2)) (by norm_num)
    have ht := abs_sub_le (q:ℝ) z a
    rw [abs_sub_comm (q:ℝ) z] at ht
    linarith only [ht,ha,hh.small,hs,show 2/X = 128*(1/(64*X)) by ring,
      show 0 < 1/(64*X) by positivity]
  · apply he.trans
    apply (mul_le_mul_of_nonneg_left (hh j hl) (by norm_num : (0:ℝ) ≤ 2)).trans
    change 2*(allowance j/(q.den:ℝ)^2) ≤ 2/(B^2/allowance j)
    rw [div_div_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hB.le hd 2)

end Sumsets.Spectra.Cut
