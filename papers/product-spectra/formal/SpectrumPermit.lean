module

public import SpectrumParameters

/-! Endpoint and terminal tests survive if the chosen terminal ratio lies in the scalar field. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t i j r p : ℝ} {P Q B : Entry} {m n : ℕ} {D : Data} {L : Filter ℝ} {u f g : ℝ → ℝ} {R : Shift d L u}

namespace Shift

open Many.Data

theorem ratio (R : Shift d L u) (h : Inputs D) (hi : i ∈ D.I)
    (ha : 0 < D.a i) (ht : t ∈ K d) (hf : R.Maps t f) (hb : D.a i*t ≤ t-i) :
    R.Maps (value i (D.a i) t) (fun y => value i (D.a i) (f y)) := by
  have hx := h.arg hi
  have he := h.level hi
  have hs := Data.sep hi ha hb
  have hg := (R.const he).mul (hf.sub R.one) (he.mem d)
  have hn := (hf.sub (R.const hx)).sub (R.const he)
  have hc := hg.div hn ((K d).sub_mem ((K d).sub_mem ht (hx.mem d)) (he.mem d))
    (by linarith only [hs])
  exact (R.two.sub hc).div (R.one.add hf) ((K d).add_mem (K d).one_mem ht)
    (by linarith only [hs,ha,Data.one hi])

theorem permit (R : Shift d L u) (h : Inputs D) (hp : Permit D d t)
    (ht : t ∈ K d) (hf : R.Maps t f) : ∀ᶠ y in L, Permit D (u y) (f y) := by
  have hi : ∀ᶠ y in L, ∀ i ∈ D.I, 0 < D.a i →
      D.a i * f y ≤ f y-i ∧ u y ≤ value i (D.a i) (f y) := by
    apply D.finite.eventually_all.mpr
    intro i hi
    by_cases ha : 0 < D.a i
    · obtain ⟨hb,hv⟩ := hp.2 i hi ha
      have hh := (R.const (h.level hi)).mul hf ((h.level hi).mem d)
      filter_upwards [hh.le (hf.sub (R.const (h.arg hi))) hb,
        R.parameter.le (R.ratio h hi ha ht hf hb) hv] with y hy he
      exact fun _ => ⟨hy,he⟩
    exact Eventually.of_forall fun _ h₁ => (ha h₁).elim
  exact (hf.le (R.const h.time) hp.1).and hi

theorem endpoints (R : Shift d L u) (h : Inputs D) (hp : Endpoints D d) :
    ∀ᶠ y in L, Endpoints D (u y) := by
  apply (R.permit h hp.1 (h.time.mem d) (R.const h.time)).and
  apply D.finite.eventually_all.mpr
  intro i hi
  by_cases he : D.a i = 0
  · exact (R.permit h (hp.2 i hi he) ((h.arg hi).mem d) (R.const (h.arg hi))).mono
      fun _ hh _ => hh
  exact Eventually.of_forall fun _ hh => (he hh).elim

end Shift
end Sumsets.Spectra.Alg
