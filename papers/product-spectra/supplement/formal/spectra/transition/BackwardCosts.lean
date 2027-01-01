module

public import BackwardTerminal

/-! A forward crossing solves the backward equations. The admissible preimages are unique. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Inverse
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c N : ℝ} {n i : ℕ}

theorem denom {s : ℝ} (hd : d ∈ domain) (hs : s < 1) :
    0 < 2-s-4*d := by linarith only [du' hd,hs]

theorem update {s : ℝ} (hd : d ∈ domain) (hs : s < 1) :
    Φ d s = 1/4 + (s+2)/(4*((2-s)/d-1-3)) := by
  rw [Φ,show (2-s)/d-1-3 = (2-s-4*d)/d by have := dp hd; field_simp; ring]
  rw [← mul_div_assoc,div_div_eq_mul_div]
  have hp : 0 < 4*(2-s-4*d) := mul_pos (by norm_num) (denom hd hs)
  rw [← sub_eq_iff_eq_add,← sub_div,div_eq_iff hp.ne']
  ring

theorem Φ_order {s t : ℝ} (hd : d ∈ domain) (he : e ∈ domain) (hle : d ≤ e)
    (hs : s ∈ Ioo (1/4) 1) (ht : t ∈ Ioo (1/4) 1) (hst : s ≤ t) :
    Φ d s ≤ Φ e t ∧ (s < t → Φ d s < Φ e t) := by
  rw [update hd hs.2,update he ht.2]
  have hp : 0 < 4*((2-t)/e-1-3) := by
    have hx : 4 < (2-t)/e := (lt_div_iff₀ (dp he)).2 (by linarith only [denom he ht.2])
    linarith only [hx]
  have hab : 4*((2-t)/e-1-3) ≤ 4*((2-s)/d-1-3) := by
    have ha := div_le_div_of_nonneg_left (show 0 ≤ 2-t by linarith only [ht.2]) (dp hd) hle
    have hb := div_le_div_of_nonneg_right (sub_le_sub_left hst 2) (dp hd).le
    linarith only [ha,hb]
  have h := div_le_div_of_nonneg_left (show 0 ≤ s+2 by linarith only [hs.1]) hp hab
  exact ⟨add_le_add_right (h.trans (div_le_div_of_nonneg_right (by linarith only [hst]) hp.le)) _,
    fun hh => add_lt_add_right (h.trans_lt (div_lt_div_of_pos_right (by linarith only [hh]) hp)) _⟩

theorem costs_cross (H : Cross c d θ (n+1)) : Costs c d n (second.S d θ) := by
  obtain ⟨h,k⟩ := first_cross H
  refine ⟨by norm_num [S,second],fun j _ =>
    ⟨(strip H.rate H.first j).1,su H.rate H.first j⟩,?_,
    ⟨_,h,k,eq_sub_of_add_eq (charge H.rate θ H.index)⟩⟩
  intro i hi _
  rw [cost_step,T_pos_index hi,update H.rate (su H.rate H.first i)]

variable {u v : ℕ → ℝ}

/-- An order between two costs propagates towards the terminal cost. -/
theorem propagate (hu : Costs c d n u) (hv : Costs c e n v) (hd : d ∈ domain)
    (he : e ∈ domain) (hle : d ≤ e) (hi : 1 ≤ i) (hi' : i ≤ n+1) (hs : u i ≤ v i) :
    u (n+1) ≤ v (n+1) ∧ (u i < v i → u (n+1) < v (n+1)) := by
  suffices ∀ j, i ≤ j → j ≤ n+1 → u j ≤ v j ∧ (u i < v i → u j < v j) from
    this (n+1) hi' le_rfl
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hj'
    by_cases ha : i = j+1
    · subst i
      exact ⟨hs,id⟩
    have hjn : j ≤ n := by omega
    obtain ⟨hl,ht⟩ := ih (by omega) (by omega)
    rw [hu.step j (by omega) hjn,hv.step j (by omega) hjn]
    obtain ⟨h,h'⟩ := Φ_order hd he hle (hu.range j (by omega)) (hv.range j (by omega)) hl
    exact ⟨h,fun h => h' (ht h)⟩

theorem Costs.equations (hu : Costs c d n u) : Equations c d n u := by
  obtain ⟨t,ht,hs,_⟩ := hu.terminal
  exact ⟨hu.initial,hu.step,t,ht,hs⟩

/-- The other preimage is arbitrary. A pole cannot map to a positive cost. -/
theorem recover {s t : ℝ} (hd : d ∈ domain) (hs : s < 1)
    (hp : 0 < Φ d s) (he : Φ d s = Φ d t) : s = t := by
  have hn : 4*(2-t-4*d) ≠ 0 := by
    intro h
    have hz : Φ d t = 0 := by rw [Φ,h,div_zero]
    exact hp.ne' (he.trans hz)
  rw [Φ,Φ,div_eq_div_iff (mul_pos (by norm_num) (denom hd hs)).ne' hn] at he
  have h0 : 0 < 16*d*(1-d) :=
    mul_pos (mul_pos (by norm_num) (dp hd)) (sub_pos.mpr (du hd))
  apply mul_left_cancel₀ h0.ne'
  linarith only [he]

theorem Costs.same (hu : Costs c d n u) (hv : Equations c d n v)
    (hd : d ∈ domain) (i : ℕ) (hi : i ≤ n+1) : u i = v i := by
  obtain ⟨s,hs,h₁,_⟩ := hu.terminal
  obtain ⟨t,ht,h₂⟩ := hv.terminal
  have h : u (n+1) = v (n+1) := by
    rw [h₁,h₂,le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)]
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ j hj ih =>
    by_cases hj0 : j = 0
    · rw [hj0,hu.initial,hv.initial]
    have hk := (hu.range (j+1) hj).1
    rw [hu.step j (by omega) (by omega)] at hk ih
    rw [hv.step j (by omega) (by omega)] at ih
    exact recover hd (hu.range j (by omega)).2 (lt_trans (by norm_num) hk) ih

theorem Costs.certify (hu : Costs c d n u) (hv : Equations c d n v)
    (hd : d ∈ domain) : Costs c d n v := by
  refine ⟨hv.initial,fun i hi => ?_,hv.step,?_⟩
  · rw [← hu.same hv hd i hi]
    exact hu.range i hi
  rw [← hu.same hv hd (n+1) le_rfl]
  exact hu.terminal

theorem Costs.value_eq (hu : Costs c d n u) (hd : d ∈ domain) : B n c d = value n u := by
  have hs : {r : ℝ | ∃ v, Equations c d n v ∧ r = value n v} = {value n u} := by
    ext r
    rw [mem_singleton_iff]
    change (∃ v, Equations c d n v ∧ r = value n v) ↔ _
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [value,value,← hu.same hv hd (n+1) le_rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [← hu.same hv hd (j+1) (by have := Finset.mem_range.mp hj; omega)]
    intro hr
    exact ⟨u,hu.equations,hr⟩
  rw [B,hs,csInf_singleton]

end Sumsets.Spectra.IntegerFamily.Inverse
