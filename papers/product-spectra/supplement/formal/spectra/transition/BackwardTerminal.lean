module

public import BackwardQuestion
public import SpectrumAllReal

/-! The crossing is the first admissible ratio, including at the ends of the transition. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Inverse
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c N : ℝ} {n i : ℕ}

theorem hZ_eq (c t : ℝ) (hc : 0 < c) : hZ c t = c*(t-1)/(t-5-c) := by
  rw [hZ,div_sub_one (ne_of_gt hc),div_div_eq_mul_div,mul_comm]

theorem denominator (hc : c ∈ rangeC) {x : ℝ} (hx : 5/(1-c) ≤ x) :
    0 < x-5-c := by
  have hp : 0 < 1-c := by linarith only [hc.2]
  have hb : 5 < x := lt_of_lt_of_le ((lt_div_iff₀ hp).2 (by linarith only [hc.1])) hx
  linarith only [(div_le_iff₀ hp).mp hx,mul_lt_mul_of_pos_right hb hc.1,hc.1]

theorem first_cross (H : Cross c d θ n) :
    firstHit d c (second.T d θ n) ∧ second.S d θ n = hZ c (second.T d θ n) := by
  let t := second.T d θ n
  let s := second.S d θ n
  have hc := H.parameter
  have h0 : 5/(1-c) ≤ t := by
    rw [div_le_iff₀ (by linarith only [hc.2] : 0 < 1-c)]
    have hh := mul_lt_mul_of_pos_left (ratio_gt H.rate H.first n) hc.1
    dsimp only [t]
    linarith only [hh,H.bill]
  have hK : s = hZ c t := by
    rw [hZ_eq _ _ hc.1,eq_div_iff (denominator hc h0).ne']
    dsimp only [t,s]
    linarith only [H.product]
  have hq : s + d*(1+t) = 2 := charge H.rate θ H.index
  refine ⟨⟨⟨h0,?_⟩,?_⟩,hK⟩
  · change d*(1+t) ≤ 2-hZ c t
    linarith only [hq,hK]
  rintro x ⟨hx,hr⟩
  change t ≤ x
  by_contra! hxt
  have hs : 1/4 < s := (strip H.rate H.first n).1
  have hn : t < 201/40 := H.near
  have hp := denominator hc hx
  have hv : d*(x-5-c) < s-c := by
    linarith only [mul_lt_mul_of_pos_right (du H.rate) hp,hs,hn,hxt]
  have h1 : hZ c x ≤ 2-d*(1+x) := by linarith only [hr]
  rw [hZ_eq _ _ hc.1,div_le_iff₀ hp] at h1
  have h2 : (t-5)*s = c*(s+t-1) := H.product
  linarith only [h1,h2,congrArg (fun y => y*(x-5-c)) hq,
    mul_lt_mul_of_pos_right hv (sub_pos.mpr hxt)]

theorem standard_hit (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    hit n c (delta n 1 c) := by
  have H := standard hc hn
  rw [hit,← full_s,← full_t]
  exact ⟨⟨H.lo (Or.inr rfl),H.hi⟩,first_cross H⟩

theorem hit_eq (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    hit n c d ↔ d = delta n 1 c := by
  refine ⟨?_,fun he => he.symm ▸ standard_hit hc hn⟩
  rw [hit,← full_s,← full_t]
  rintro ⟨hd,ht,hs⟩
  have hr : d ∈ domain := ⟨hd.1.le,hd.2.le⟩
  have hq := denominator hc ht.1.1
  rw [hZ_eq _ _ hc.1,eq_div_iff hq.ne'] at hs
  apply Cross.unique _ (standard hc hn)
  refine ⟨hc,hr,full_param,hn,sub_eq_zero.mpr ?_⟩
  rw [endRatio]
  apply mul_right_cancel₀ (sp hr full_param n).ne'
  rw [mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ (sp hr full_param n).ne']
  linarith only [hs]

theorem endpoint (hc : c ∈ rangeC) (hn : 1 ≤ n) : δ n c = delta n 1 c := by
  have hs : {d | hit n c d} = {delta n 1 c} := by
    ext d
    exact hit_eq hc hn
  rw [δ,hs,csInf_singleton]

theorem product_time (hc : c ∈ rangeC) (hn : 1 ≤ n) : P n c = elapsed n 1 c := by
  rw [P,endpoint hc hn,← full_p,elapsed]

end Sumsets.Spectra.IntegerFamily.Inverse
