module

public import SpectrumPrice

/-! Transport weak inequalities, equalities and maxima even on their boundaries. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t : ℝ} {D : Data} {L : Filter ℝ} {u f g : ℝ → ℝ} {R : Shift d L u}

namespace Shift

/-- Simultaneous preservation always means the intersection of finitely many neighbourhoods. -/
@[expose] def Maps (R : Shift d L u) (x : ℝ) (f : ℝ → ℝ) : Prop := ∀ᶠ y in L, R.F x y = f y

theorem keep (R : Shift d L u) (x : ℝ) : R.Maps x (R.F x) := Eventually.of_forall fun _ => rfl

theorem const (R : Shift d L u) (hx : Rational x) : R.Maps x (fun _ => x) := R.fixed _ hx

theorem parameter (R : Shift d L u) : R.Maps d u := R.moves

theorem zero (R : Shift d L u) : R.Maps 0 (fun _ => 0) := R.const Rational.zero

theorem one (R : Shift d L u) : R.Maps 1 (fun _ => 1) := R.const Rational.one

theorem two (R : Shift d L u) : R.Maps 2 (fun _ => 2) := R.const Rational.two

namespace Maps

theorem add (h : R.Maps a f) (g' : R.Maps b g) : R.Maps (a+b) (fun y => f y+g y) := by
  filter_upwards [R.add a b,h,g'] with y hy hf hg
  rw [hy,hf,hg]

theorem sub (h : R.Maps a f) (g' : R.Maps b g) : R.Maps (a-b) (fun y => f y-g y) := by
  filter_upwards [R.add (a-b) b,h,g'] with y hy hf hg
  rw [sub_add_cancel,hf,hg] at hy
  linarith only [hy]

theorem mul (h : R.Maps a f) (g' : R.Maps b g) (ha : a ∈ K d) :
    R.Maps (a*b) (fun y => f y*g y) := by
  filter_upwards [R.mul a ha b,h,g'] with y hy hf hg
  rw [hy,hf,hg]

theorem div (h : R.Maps a f) (g' : R.Maps b g) (hb : b ∈ K d) (hn : b ≠ 0) :
    R.Maps (a/b) (fun y => f y/g y) := by
  filter_upwards [R.mul b hb (a/b),h,g',(R.near b).eventually_ne hn] with y hy hf hg he
  rw [mul_div_cancel₀ _ hn,hf] at hy
  rw [← hg,eq_div_iff he,mul_comm,← hy]

theorem tendsto (h : R.Maps a f) : Tendsto f L (𝓝 a) := (R.near a).congr' h

theorem eq (h : R.Maps a f) (g' : R.Maps b g) (he : a = b) : ∀ᶠ y in L, f y = g y := by
  filter_upwards [h,g'] with y hf hg
  rw [← hf,← hg,he]

theorem lt (h : R.Maps a f) (g' : R.Maps b g) (he : a < b) : ∀ᶠ y in L, f y < g y :=
  h.tendsto.eventually_lt g'.tendsto he

theorem le (h : R.Maps a f) (g' : R.Maps b g) (he : a ≤ b) : ∀ᶠ y in L, f y ≤ g y := by
  rcases he.eq_or_lt with he|he
  · exact (h.eq g' he).mono fun _ e => e.le
  exact (h.lt g' he).mono fun _ e => e.le

theorem max (h : R.Maps a f) (g' : R.Maps b g) :
    R.Maps (max a b) (fun y => max (f y) (g y)) := by
  rcases le_total a b with he|he
  · filter_upwards [h.le g' he,g'] with y hy hg
    rw [max_eq_right he,max_eq_right hy,hg]
  filter_upwards [g'.le h he,h] with y hy hf
  rw [max_eq_left he,max_eq_left hy,hf]

end Maps

end Shift
end Sumsets.Spectra.Alg
