module

public import SpectrumTailOrder

/-! Closed alternatives for the graph of the dimension. On any bounded input interval finitely many indices suffice. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


/-- Both alternatives are closed, including a stationary first step at a shared boundary. -/
@[expose] def cert (n : ℕ) (N d θ : ℝ) :=
  residual (cOf N) d θ n = 0 ∧
    ((θ = 1 ∧ second.Q d θ n ≤ qOf N ∧ qOf N ≤ second.ell * second.Q d θ n) ∨
     (2 ≤ n ∧ second.Q d θ n = qOf N))

theorem factor_upper (θ : ℝ) : second.factor θ ≤ second.ell := by
  rw [factor]
  split
  · exact le_rfl
  rw [ell_value]; norm_num

theorem factor_lower (θ : ℝ) : 1 ≤ second.factor θ := by
  rw [factor]
  split
  · rw [ell_value]; norm_num
  exact le_rfl

theorem certify (h : 66822 ≤ N) (H : Drive second d (cOf N) θ n) : cert n N d θ := by
  obtain ⟨hc,hq,he⟩ := large h
  have hs := H.stop
  rw [he] at hs
  refine ⟨(drive_cross H hc).root,?_⟩
  have hl := H.start.trans_eq he
  by_cases hh : θ = 1
  · exact .inl ⟨hh,hl,hs.trans (mul_le_mul_of_nonneg_right (factor_upper θ) (H.pp n).le)⟩
  rw [factor,ite_eq_right hh,one_mul] at hs
  refine .inr ⟨?_,le_antisymm hl hs⟩
  by_contra! hn
  have hi := H.index
  have hz := H.before (show 0 < n from hi)
  have hu : second.Q d θ 1 < 8 := by
    rw [Q,Q,one_mul,len_eq]
    change second.T d θ 0 < 5 at hz
    linarith only [hz]
  rw [show n = 1 by omega] at hs
  exact hu.not_ge (hq.trans hs)

theorem cert_select (h : 66822 ≤ N) (hd : d ∈ domain) (he : θ ∈ unit)
    (hn : 1 ≤ n) (hc : cert n N d θ) : Selected N d := by
  obtain ⟨hp,_,hq⟩ := large h
  have hx : Cross (cOf N) d θ n := ⟨hp,hd,he,hn,hc.1⟩
  rcases hc.2 with ⟨rfl,hl,hu⟩|⟨hk,ht⟩
  · exact ⟨n,1,hx.drive (Or.inr rfl) zero_lt_one (hl.trans_eq hq.symm)
      (by rw [hq,factor,ite_eq_left rfl]; exact hu)⟩
  rcases he.1.eq_or_lt with hz|hz
  · subst θ
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hk' : 1 ≤ k := by omega
    have hδ : delta k 1 (cOf N) = d := (delta_zero hp hk').symm.trans hx.delta_eq
    have H := standard hp hk'
    rw [hδ] at H
    rw [(zero_shift d k).2.2] at ht
    refine ⟨k,1,H.drive (Or.inr rfl) zero_lt_one ?_ ?_⟩
    · rw [hq,← ht]
      exact le_mul_of_one_le_left (qp hd full_param k).le (by rw [ell_value];norm_num)
    rw [hq,factor,ite_eq_left rfl,ht]
  refine ⟨n,θ,hx.drive (Or.inl hk) hz (ht.trans hq.symm).le ?_⟩
  rw [hq,← ht]
  exact le_mul_of_one_le_left (qp hd he n).le (factor_lower θ)

theorem count_bound (h : 66822 ≤ N) (H : Drive second d (cOf N) θ n) : (n:ℝ) ≤ N := by
  have hp := (time_lower (d:=d) (θ:=θ) ⟨H.lo.le,H.hi.le⟩ (Ioc_subset_Icc_self H.fraction) n).trans
    (H.start.trans_eq (large h).2.2)
  have hl : 1+(n:ℝ)*1 ≤ second.ell^n :=
    (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) n).trans
      (pow_le_pow_left₀ (by norm_num) (by rw [ell_value]; norm_num) _)
  unfold qOf at hp
  linarith only [hl,hp,h]

end Sumsets.Spectra.IntegerFamily
