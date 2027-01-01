module

public import ProductChoice
public import TrackOrders

/-! The budget in each coordinate is proportional to its own interval length. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {R U P F κ ν ρ D z l c : ℝ} {X Y : Box}

theorem initial_cost (hl : 0 < l) (hr : 2 < R) (hd : 0 < D) :
    ∃ L, Paid D l R L := by
  have hu : Tendsto (fun L : ℝ => fee R l L) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_atTop (by linarith : 0 < R)).const_div_atTop (1:ℝ)
    have h₂ := (tendsto_rpow_atTop (sub_pos.mpr hr)).const_div_atTop l
    have ht := (h₁.add h₂).const_mul (128/(1-4/(2:ℝ)^R))
    rw [add_zero,mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    dsimp [fee]
    rw [Real.rpow_sub hL,Real.rpow_two]
    field_simp
  exact ((eventually_ge_atTop 1).and (hu.eventually
    (ge_mem_nhds (by positivity : 0 < l/(128*D^2))))).exists

theorem reset_cost (hρ : 0 < ρ) (hd : 0 < D) (hr : 2 < R) (hk : 0 < κ)
    (hg : ν < κ*R) :
    ∀ᶠ P : ℝ in atTop, Paid D (ρ*half P ν) R (P^κ) := by
  have h₁ := (tendsto_rpow_atTop (sub_pos.mpr hg)).const_div_atTop (2/ρ)
  have h₂ := (tendsto_rpow_atTop (mul_pos hk (sub_pos.mpr hr))).const_div_atTop (1:ℝ)
  have ht := (h₁.add h₂).const_mul (128/(1-4/(2:ℝ)^R))
  rw [add_zero,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : (0:ℝ)<1/(128*D^2))),
    eventually_gt_atTop 1] with P hp hP
  have hP' := zero_lt_one.trans hP
  refine ⟨Real.one_le_rpow hP.le hk.le,?_⟩
  have hm : 0 < half P ν := by unfold half; positivity
  have he : fee R (ρ*half P ν) (P^κ) =
      (128/(1-4/(2:ℝ)^R) * ((2/ρ)/P^(κ*R-ν)+1/P^(κ*(R-2)))) * (ρ*half P ν) := by
    unfold fee half
    rw [Real.rpow_sub hP',Real.rpow_mul hP'.le κ R,Real.rpow_mul hP'.le κ (R-2),
      Real.rpow_sub (by positivity) R,Real.rpow_two]
    field_simp
  rw [he,show ρ*half P ν/(128*D^2) = (1/(128*D^2))*(ρ*half P ν) by ring]
  exact mul_le_mul_of_nonneg_right hp (mul_pos hρ hm).le

@[expose] def Good (X : Box) (z D R U : ℝ) : Prop :=
  0 < X.l ∧ 2*X.l < |X.c| ∧
    Paid D (X.l/4) R X.A ∧ Paid D (|z| *(X.l/4)) U X.B

@[expose] def flip (X : Box) (z : ℝ) : Box :=
  ⟨z*X.c,|z| *X.l,X.B,X.A⟩

theorem flip_flip (X : Box) (hz : z ≠ 0) : flip (flip X z) z⁻¹ = X := by
  simp [flip,hz,abs_ne_zero.mpr hz]

theorem mem_flip (hz : z ≠ 0) {x : ℝ} :
    z*x ∈ (flip X z).body ↔ x ∈ X.body := by
  simp only [Box.body,flip,mem_ofPred_eq,← mul_sub,abs_mul]
  rw [mul_left_comm]
  exact mul_le_mul_iff_right₀ (abs_pos.mpr hz)

theorem Good.flip (h : Good X z D R U) (hz : z ≠ 0) :
    Good (MulGrid.flip X z) z⁻¹ D U R := by
  have hp := abs_pos.mpr hz
  obtain ⟨hl,hc,ha,hb⟩ := h
  refine ⟨mul_pos hp hl,?_,?_,?_⟩
  · change 2*(|z| *X.l) < |z*X.c|
    rw [abs_mul,mul_left_comm]
    exact mul_lt_mul_of_pos_left hc hp
  · simpa only [MulGrid.flip,← mul_div_assoc] using hb
  · simpa [MulGrid.flip,mul_div_assoc,abs_ne_zero.mpr hz] using ha

theorem start (hz : Control z D) (hl : 0 < l) (hc : 2*l < |c|)
    (hr : 2 < R) (hu : 2 < U) :
    ∃ X : Box, Good X z D R U ∧ X.c=c ∧ X.l=l := by
  have hd := zero_lt_one.trans_le hz.one
  obtain ⟨A,hA⟩ := initial_cost (show 0 < l/4 by positivity) hr hd
  obtain ⟨B,hB⟩ := initial_cost (mul_pos (abs_pos.mpr hz.ne) (show 0 < l/4 by positivity)) hu hd
  exact ⟨⟨c,l,A,B⟩,⟨hl,hc,hA,hB⟩,rfl,rfl⟩

end Sumsets.MulGrid
