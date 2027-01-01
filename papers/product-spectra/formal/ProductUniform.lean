module

public import ProductRateQuestion
public import ProductProblem

/-! The uniform exponent recovers the exact last partner. Neither supremum needs to be attained. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory Pointwise
open Sumsets.Back

variable {r s d z a b : ℝ} {A B : Set ℝ} {t K : ℝ}

theorem uniform_lub (hz : Irrational z) (hr : 2 ≤ r) :
    IsLUB (UniformOrders z r) (uniformOrder z r) ∧
      0 ≤ uniformOrder z r ∧ uniformOrder z r ≤ 1 := by
  have h₀ : (0:ℝ) ∈ UniformOrders z r := Or.inl rfl
  have h₁ : (1:ℝ) ∈ upperBounds (UniformOrders z r) := by
    rintro u (rfl|⟨_,hh⟩)
    · exact zero_le_one
    exact (lt_of_not_ge fun h => subcritical hr h hh hz).le
  have h : IsLUB (UniformOrders z r) (uniformOrder z r) := isLUB_csSup ⟨0,h₀⟩ ⟨1,h₁⟩
  exact ⟨h,h.1 h₀,h.2 h₁⟩

theorem link_blocks (h : Linked z r d) (hk : 0 < K) (ht : r < t)
    (hm : t*(1+K) ≤ K*(d+r)) : Blocks z t K := by
  filter_upwards [(tendsto_rpow_atTop hk).eventually h,eventually_gt_atTop 1] with P he hp
  obtain ⟨q,hq,ha⟩ := he
  have hp' : 0 < P := by linarith
  have hq' := pos q
  refine ⟨q,hq.le,ha.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  rw [Real.mul_rpow hp'.le hq'.le,← Real.rpow_mul hp'.le]
  calc
    P^t * (q.den:ℝ)^t = P^t * (q.den:ℝ)^(t-r) * (q.den:ℝ)^r := by
      rw [mul_assoc,← Real.rpow_add hq',sub_add_cancel]
    _ ≤ P^t * (P^K)^(t-r) * (q.den:ℝ)^r := by
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul hp'.le,← Real.rpow_add hp']
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp.le
        (by linarith only [hm])) (by positivity)

theorem link_excludes (hr : 2 ≤ r) (hd : 0 < d) (he : r^2 < (s-r)*d)
    (h : Linked z r d) : z ∈ Obstruction r s := by
  have hp : 0 < r := by linarith
  have hh : r/d < (s-r)/r := (div_lt_div_iff₀ hd hp).mpr (by linarith only [he])
  obtain ⟨K,hk,hk'⟩ := exists_between hh
  have hK := (div_pos hp hd).trans hk
  have hK' : 0 < 1+K := by positivity
  have ha : r < s/(1+K) := (lt_div_iff₀ hK').mpr (by linarith [(lt_div_iff₀ hp).mp hk'])
  have hb : r < K*(d+r)/(1+K) := (lt_div_iff₀ hK').mpr (by linarith [(div_lt_iff₀ hd).mp hk])
  obtain ⟨t,ht,hm⟩ := exists_between (lt_min ha hb)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hm
  exact ⟨t,K,ht,hK,(lt_div_iff₀ hK').mp h₁,
    link_blocks h hK ht ((lt_div_iff₀ hK').mp h₂).le⟩

theorem obstruction_rate (hz : Irrational z) (hr : 2 ≤ r) (hs : r ≤ s) :
    z ∈ Obstruction r s ↔ r^2 < (s-r)*uniformOrder z r := by
  have hu := (uniform_lub hz hr).1
  have hp : 0 < r := by linarith
  constructor
  · rintro ⟨t,K,ht,hk,he,hh⟩
    have ht' := hp.trans ht
    have h₁ : 0 < s-r := by nlinarith
    have h₂ : r^2/(s-r) < t/K := by
      rw [div_lt_div_iff₀ h₁ hk]
      nlinarith only [mul_lt_mul_of_pos_left (show r^2 < t^2 by nlinarith) hk,
        mul_lt_mul_of_pos_left (by linarith : t*K < s-r) ht']
    obtain ⟨v,hv,hv'⟩ := exists_between h₂
    have hv₀ := (div_pos (by positivity : 0 < r^2) h₁).trans hv
    have hum := hu.1 (show v ∈ UniformOrders z r from Or.inr
      ⟨hv₀,block_link ht.le ht' hv₀ ((lt_div_iff₀ hk).mp hv') hh⟩)
    rw [mul_comm (s-r)]
    exact (div_lt_iff₀ h₁).mp (hv.trans_le hum)
  intro he
  have h₁ : 0 < s-r := lt_of_le_of_ne (sub_nonneg.mpr hs) (by
    intro hh; rw [← hh,zero_mul] at he; exact (sq_nonneg r).not_gt he)
  rw [mul_comm (s-r),← div_lt_iff₀ h₁] at he
  obtain ⟨v,hv,hv',_⟩ := hu.exists_between he
  rcases hv with rfl|⟨h₀,hv⟩
  · exact ((div_pos (sq_pos_of_pos hp) h₁).not_ge hv'.le).elim
  exact link_excludes hr h₀ (by rw [mul_comm (s-r)];exact (div_lt_iff₀ h₁).mp hv') hv

theorem uniform_criterion : UniformCriterion := by
  intro z hz r hr
  obtain ⟨h₁,h₂,h₃⟩ := uniform_lub hz hr
  have h (s : ℝ) (hs : r ≤ s) :
      z ∈ Exact r * Exact s ↔ (s-r)*uniformOrder z r ≤ r^2 := by
    apply not_iff_not.mp
    rw [not_le,← obstruction_rate hz hr hs,← mem_compl_iff,
      ((product_criterion r hr).1 s hs).1,mem_union,mem_singleton_iff]
    simp only [hz.ne_zero,false_or]
  refine ⟨h₁,h₂,h₃,h,?_⟩
  constructor
  · intro he
    by_contra hn
    have hp := h₂.lt_of_ne (Ne.symm hn)
    obtain ⟨n,ht⟩ := exists_nat_gt (r^2 / uniformOrder z r)
    have hu := ((h (r+n) (by simp)).mp (least_pair hr (Or.inl ⟨r,le_rfl,rfl⟩)
      (Or.inl ⟨r+n,by simp,rfl⟩) he))
    rw [add_sub_cancel_left] at hu
    exact hu.not_gt ((div_lt_iff₀ hp).mp ht)
  intro he
  by_contra hm
  obtain ⟨n,hn⟩ := mem_iUnion.mp ((ray_union hr).subset (show z ∈ _ from hm))
  exact hn ((h _ (by simp)).mpr (by rw [he,mul_zero];positivity))

end Sumsets.MulGrid
