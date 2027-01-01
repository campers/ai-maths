module

public import ProductLines

/-! Exactly which two uniform exponents occur on the same irrational. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ} {G L : ℕ → ℝ} {C : ℕ → Node} {v t X : ℝ}

variable {b : ℝ}

theorem join_rows (hr : 2 ≤ r) (ht : r < t) (hb : 0 ≤ b) (ha : b < a)
    (hs : (1-b)/(t-1) ≤ (1-a)/(r-1)) :
    ∃ v l : ℝ, 2 ≤ v ∧ 1 < l ∧ v-1 ≤ l ∧
      (∀ w : ℝ, t < w → b/(w-t) ≤ a/(w-r) → v ≤ w) ∧
      ∀ z : ℝ, HasLine z v l → uniformOrder z r = a ∧ uniformOrder z t = b := by
  obtain ⟨l,hl,h₁⟩ : ∃ l : ℝ, 0 < l ∧ l*(a-b)=t-r :=
    ⟨(t-r)/(a-b),div_pos (sub_pos.mpr ht) (sub_pos.mpr ha),
      div_mul_cancel₀ _ (sub_pos.mpr ha).ne'⟩
  let v := r+a*l
  have h₂ : v = t+b*l := by unfold v;linarith only [h₁]
  have h₃ : t ≤ v := h₂.ge.trans' (le_add_of_nonneg_right (mul_nonneg hb hl.le))
  have hv : 2 < v := by linarith
  have hm : v-1 ≤ l := by
    rw [div_le_div_iff₀ (by linarith : 0 < t-1) (by linarith : 0 < r-1)] at hs
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
    unfold v
    linarith only [hs,h₁,congrArg (fun x => a*x) h₁]
  refine ⟨v,l,hv.le,by linarith,hm,?_,?_⟩
  · intro w hw h
    rw [div_le_div_iff₀ (sub_pos.mpr hw) (sub_pos.mpr (ht.trans hw))] at h
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
    unfold v
    linarith only [h,congrArg (fun x => a*x) h₁]
  intro z hz
  have h₄ : (v-r)/l = a := (div_eq_iff hl.ne').mpr (by unfold v;ring)
  have h₅ : (v-t)/l = b := (div_eq_iff hl.ne').mpr (by linarith only [h₂])
  rw [hz _ hr,hz _ (hr.trans ht.le),h₄,h₅,max_eq_right (hb.trans ha.le),max_eq_right hb]
  exact ⟨rfl,rfl⟩

theorem finite_rows (hr : 2 ≤ r) (ht : r < t) (hw : t < w) :
    (∃ z ∈ Exact w, uniformOrder z r = a ∧ uniformOrder z t = b) ↔
      0 ≤ a ∧ a ≤ (w-r)/(w-1) ∧ 0 ≤ b ∧
      (1-b)/(t-1) ≤ (1-a)/(r-1) ∧ b/(w-t) ≤ a/(w-r) := by
  have hw' : 2 < w := by linarith
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    have hi := (finite_agreement hw'.le ▸ hz : z ∈ W w).1
    exact ⟨(uniform_lub hi hr).2.1,uniform_cap hr (ht.trans hw) hz,
      (uniform_lub hi (hr.trans ht.le)).2.1,uniform_slope hr ht.le hi,
      uniform_ratio hr ht.le hw hz⟩
  rintro ⟨ha,_,hb,hs,hb'⟩
  by_cases h : b < a
  · obtain ⟨v,l,hv,hl,hu,hm,he⟩ := join_rows hr ht hb h hs
    obtain ⟨z,hz,hz'⟩ := finite_line hw' hv (hm w hw hb') hl hu
    exact ⟨z,hz,he z hz'⟩
  have hh : b = 0 := by
    rw [div_le_div_iff₀ (sub_pos.mpr hw) (sub_pos.mpr (ht.trans hw))] at hb'
    nlinarith only [hb,hb',mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_pos.mpr hw).le,
      mul_nonneg hb (sub_pos.mpr ht).le,ht]
  have hh' : a = 0 := by linarith
  obtain ⟨z,hz,hz'⟩ := finite_line hw' (le_refl (2:ℝ)) hw'.le
    (show (1:ℝ) < 2 by norm_num) (by norm_num)
  refine ⟨z,hz,?_⟩
  rw [hz' r hr,hz' t (hr.trans ht.le),hh,hh']
  constructor <;> apply max_eq_left <;> linarith

theorem infinite_rows (hr : 2 ≤ r) (ht : r < t) :
    (∃ z : ℝ, Liouville z ∧ uniformOrder z r = a ∧ uniformOrder z t = b) ↔
    0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ (1-b)/(t-1) ≤ (1-a)/(r-1) := by
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    exact ⟨(uniform_lub hz.irrational (hr.trans ht.le)).2.1,
      uniform_fall hr ht.le hz.irrational,(uniform_lub hz.irrational hr).2.2,
      uniform_slope hr ht.le hz.irrational⟩
  rintro ⟨hb,ha,hu,hs⟩
  rcases ha.eq_or_lt with rfl|ha
  · obtain ⟨z,hz,hz'⟩ := constant_line hb hu
    exact ⟨z,hz,hz' r hr,hz' t (hr.trans ht.le)⟩
  obtain ⟨v,l,hv,hl,hm,_,he⟩ := join_rows hr ht hb ha hs
  obtain ⟨z,hz,hz'⟩ := infinite_line hv hl hm
  exact ⟨z,hz,he z hz'⟩

theorem two_rows : TwoRows :=
  ⟨fun _ _ _ _ _ => finite_rows,fun _ _ _ _ => infinite_rows⟩


theorem last_value (hz : Irrational z) (hr : 2 ≤ r) (hs : r ≤ s) :
    (∀ u : ℝ, r ≤ u → (z ∈ Exact r * Exact u ↔ u ≤ s)) ↔
    r < s ∧ uniformOrder z r = r^2/(s-r) := by
  have h := (uniform_criterion z hz r hr).2.2.2.1
  constructor
  · intro hh
    have hu := (uniform_lub hz hr).2.2
    have he := (h s hs).mp ((hh s hs).mpr le_rfl)
    have hm : (s-r)*uniformOrder z r = r^2 := by
      by_contra hn
      let d := r^2 - (s-r)*uniformOrder z r
      have hd : 0 < d := sub_pos.mpr (he.lt_of_ne hn)
      have hp := mul_le_mul_of_nonneg_left hu hd.le
      have hu' : s+d ≤ s := (hh (s+d) (by linarith)).mp ((h _ (by linarith)).mpr (by
        have hd' : d = r^2-(s-r)*uniformOrder z r := rfl
        linarith only [hp,hd']))
      linarith
    have ht : r < s := hs.lt_of_ne fun he' => by rw [he',sub_self,zero_mul] at hm;nlinarith
    exact ⟨ht,(eq_div_iff (sub_pos.mpr ht).ne').mpr (by linarith only [hm])⟩
  rintro ⟨ht,he⟩ u hu
  rw [h _ hu,he,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr ht),
    mul_comm (r^2),mul_le_mul_iff_left₀ (by positivity : 0 < r^2)]
  exact sub_le_sub_iff_right r

theorem seven_cutoffs : SevenCutoffs := by
  intro u hu
  by_cases ht : 3 < u
  · have h (z : ℝ) (hz : z ∈ Exact 7) :
        ((∀ s : ℝ, 2 ≤ s → (z ∈ Exact 2 * Exact s ↔ s ≤ 7)) ∧
        (∀ s : ℝ, 3 ≤ s → (z ∈ Exact 3 * Exact s ↔ s ≤ u))) ↔
        uniformOrder z 2 = 4/5 ∧ uniformOrder z 3 = 9/(u-3) := by
      have hi := (finite_agreement (show (2:ℝ) ≤ 7 by norm_num) ▸ hz : z ∈ W 7).1
      rw [last_value hi le_rfl (show (2:ℝ) ≤ 7 by norm_num),
        last_value hi (show (2:ℝ) ≤ 3 by norm_num) hu]
      norm_num [ht]
    rw [exists_congr fun z => and_congr_right (h z),
      finite_rows le_rfl (show (2:ℝ) < 3 by norm_num) (show (3:ℝ) < 7 by norm_num)]
    have hp : 0 < u-3 := sub_pos.mpr ht
    have he : 0 ≤ 9/(u-3) := by positivity
    have h₁ : 3/5 ≤ 9/(u-3) ↔ u ≤ 18 := by rw [le_div_iff₀ hp];constructor <;> intro h₃ <;> linarith
    have h₂ : 9/(u-3) ≤ 16/25 ↔ 273/16 ≤ u := by
      rw [div_le_iff₀ hp];constructor <;> intro h₃ <;> linarith
    rw [← h₁,← h₂]
    constructor
    · rintro ⟨_,_,_,ha,hb⟩
      constructor <;> linarith
    rintro ⟨ha,hb⟩
    exact ⟨by norm_num,by norm_num,he,by linarith,by linarith⟩
  constructor
  · rintro ⟨z,hz,_,h⟩
    have hi := (finite_agreement (show (2:ℝ) ≤ 7 by norm_num) ▸ hz : z ∈ W 7).1
    exact (ht (((last_value hi (by norm_num) hu).mp h).1)).elim
  rintro ⟨h,_⟩
  linarith

end Sumsets.MulGrid
