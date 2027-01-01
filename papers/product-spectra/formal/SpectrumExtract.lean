module

public import SpectrumFormula
public import SpectrumRetention

/-! Read a template off each realisation. All the rows come from one sequence of denominators. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Record
open Sumsets.Back Sumsets.MulGrid Sumsets.Spectra.Cut Sumsets.Spectra.History

variable {z x y a b d l X A W : ℝ} {p : ℕ → ℚ} {q r : ℚ} {Y T L S U : ℕ → ℝ}

theorem low_of_bounds (hl : ∀ n, a ≤ Y n) (hu : ∀ n, Y n ≤ b) :
    Low Y (liminf Y atTop) := by
  refine ⟨fun c hc => ?_,fun c hc => ?_⟩
  · exact (eventually_lt_of_lt_liminf hc
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall hl))).mono fun _ h => h.le
  exact frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le _ hu) hc

theorem make_scores {M : ℝ} (r : RangeBounds T L l M) (y : ℝ) :
    ∃ U, U 0 = 0 ∧ Scores T L U y := by
  let V : ℕ → ℝ := Nat.rec 0 (fun n v => max v (T n-y)/L n)
  exact ⟨V,rfl,⟨le_rfl,zero_le_one⟩,fun n => div_mul_cancel₀ _ (r.pos n).ne'⟩

theorem make_costs {M : ℝ} (r : RangeBounds T L l M) :
    ∃ S, S 0 = 0 ∧ Costs T L S ∧ Low (rate T S) (liminf (rate T S) atTop) := by
  let V : ℕ → ℝ := Nat.rec 0 (fun n v => (v+T n-1)/L n)
  have hv : Costs T L V := ⟨⟨le_rfl,zero_le_one⟩,fun n => div_mul_cancel₀ _ (r.pos n).ne'⟩
  refine ⟨V,rfl,hv,low_of_bounds (rate_floor r hv) (b:=1) ?_⟩
  intro n
  apply (div_le_iff₀ (by linarith only [r.low n] : 0 < 1+T n)).mpr
  linarith only [r.low n,(hv.bounds r n).1]

theorem Run.scores (h : Run z x p) {M : ℝ} (r : RangeBounds (ratio z p) (total p) l M)
    (hy : x ≤ y) :
    ∃ U, U 0 = 0 ∧ Scores (ratio z p) (total p) U y ∧ Low U (f z y) := by
  obtain ⟨V,hv,hv'⟩ := make_scores r y
  have he i := hv'.bounds r (h.arg.trans hy) i
  have hh := low_of_bounds (fun i => (he i).1) (fun i => (he i).2)
  exact ⟨V,hv,hv',by
    rw [h.starts.uniform r (h.arg.trans hy) hv' h.irr h.hits (h.caps hy) hh]
    exact hh⟩

variable {I : Set ℝ} {a : ℝ → ℝ}

theorem extract (h : First W I a x) (hz : z ∈ levels W I a) :
    ∃ p T L S e, Trace z (1+a x/2) p T L ∧ Template W I a T L S ∧ Low (rate T S) e ∧
      ∀ d : ℝ, 0 ≤ d → d < a x → ∀ᶠ i in atTop, x+d*L i ≤ T i := by
  obtain ⟨hx,h₁,h₂,h₃,h₄⟩ := h
  have he := hz.2 x hx
  have hp : 0 < f z x := he.symm ▸ h₃
  have hw := h₁.trans_lt h₂
  obtain ⟨p,hp',ht⟩ := retain (irr hw hz.1) h₁ hp
  rw [he] at ht
  have hl : 1 < 1+a x/2 := lt_add_of_pos_right _ (half_pos h₃)
  obtain ⟨M,r⟩ := hp'.wide hz.1 h₂ hp hl ht
  obtain ⟨S,hS,hc,hlow⟩ := make_costs r
  refine ⟨p,_,_,S,_,hp'.trace hl ht,⟨hw,hp'.high hz.1 h₂,⟨_,hl,fun n =>
    ⟨ht n,hp'.clipped n⟩⟩,hS,hc,?_⟩,hlow,fun d hd hd' => hp'.floor hd (by rwa [he])⟩
  intro y hy
  rw [← hz.2 y hy]
  exact ⟨h₁.trans (h₄ y hy),hp'.scores r (h₄ y hy)⟩

end Sumsets.Spectra.Record
