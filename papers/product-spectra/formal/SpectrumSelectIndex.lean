module

public import SpectrumBoundary

/-! Either the maximal trajectory suffices or the next length with a shorter initial jump realises the time budget. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem Cross.drive (H : Cross c d θ n) (ht : 2 ≤ n ∨ θ = 1) (hp : 0 < θ)
    (hlo : second.Q d θ n ≤ second.g/c)
    (hhi : second.g/c ≤ second.factor θ*second.Q d θ n) : Drive second d c θ n := by
  have hf : second.factor θ < second.endRatio d θ n := by
    apply lt_trans _ (ratio_gt H.rate H.first n)
    apply lt_trans _ H.beyond
    unfold factor
    split
    · rw [ell_value]; norm_num
    norm_num
  exact ⟨Or.inr rfl,H.index,⟨hp,H.first.2⟩,H.lo ht,H.hi,H.beyond,
    H.near.le.trans (by norm_num [second]),(eq_div_iff (rp H.rate H.first n).ne').mpr
    H.bill.symm,hlo,hhi,hhi.trans_lt (mul_lt_mul_of_pos_right hf (qp H.rate H.first n))⟩

theorem transition (hc : c ∈ rangeC) (hn : 1 ≤ n) {q : ℝ}
    (hl : second.ell*elapsed n 1 c < q) (hu : q < elapsed (n+1) 1 c) :
    ∃ θ ∈ Ioo (0:ℝ) 1, elapsed (n+1) θ c = q := by
  have he : ContinuousOn (fun θ => elapsed (n+1) θ c) unit :=
    cont_elapsed continuousOn_const continuousOn_id (fun _ _ => hc) (fun _ h => h)
      (by omega) (fun _ _ => Or.inl (by omega))
  rw [← elapsed_zero hc hn] at hl
  exact intermediate_value_Ioo zero_le_one he (show q ∈ Ioo (elapsed (n+1) 0 c)
    (elapsed (n+1) 1 c) from ⟨hl,hu⟩)

theorem select_index (hc : c ∈ rangeC) (hq : 8 ≤ second.g/c) :
    ∃ (d : ℝ) (n : ℕ) (θ : ℝ), Drive second d c θ n := by
  obtain ⟨n,hn,hl,hu⟩ := bracket hc hq
  rcases le_or_gt (second.g/c) (second.ell*elapsed n 1 c) with h|h
  · refine ⟨delta n 1 c,n,1,(standard hc hn).drive (Or.inr rfl) zero_lt_one hl ?_⟩
    rw [factor,ite_eq_left rfl]
    exact h
  obtain ⟨θ,he,ht⟩ := transition hc hn h hu
  have hx := cross hc (Ioo_subset_Icc_self he) (n:=n+1) (by omega) (Or.inl (by omega))
  refine ⟨delta (n+1) θ c,n+1,θ,hx.drive (Or.inl (by omega)) he.1 ht.le ?_⟩
  rw [factor,ite_eq_right he.2.ne,one_mul]
  exact ht.ge

theorem selection (h : 66822 ≤ N) : ∃ d, Selected N d := by
  obtain ⟨hc,hq,he⟩ := large h
  exact select_index hc (hq.trans_eq he.symm)

end Sumsets.Spectra.IntegerFamily
