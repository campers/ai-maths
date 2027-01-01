module

public import SpectrumPermit

/-! Transfer a whole finite history, including tied maxima and equality of adjacent endpoints. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t i j r p : ℝ} {P Q B : Entry} {m n : ℕ} {D : Data} {L : Filter ℝ} {u f g : ℝ → ℝ} {R : Shift d L u}

namespace Shift

variable {P' Q' B' : ℝ → Entry}

/-- Only prescribed coordinates have constraints. Other values of the height function are free. -/
structure Over (R : Shift d L u) (D : Data) (P : Entry) (P' : ℝ → Entry) : Prop where
  time : R.Maps P.p (fun y => (P' y).p)
  cost : R.Maps P.J (fun y => (P' y).J)
  height : ∀ i ∈ D.I, R.Maps (P.V i) (fun y => (P' y).V i)

theorem any (R : Shift d L u) (D : Data) (P : Entry) :
    ∃ P', R.Over D P P' :=
  ⟨fun y => ⟨R.F P.p y,R.F P.J y,fun i => R.F (P.V i) y⟩,
    R.keep _,R.keep _,fun _ _ => R.keep _⟩

theorem initial (R : Shift d L u) (h : Inputs D) (r p : ℝ) :
    R.Over D (beginAt D r p) (fun y => beginAt D (R.F r y) (R.F p y)) :=
  ⟨R.keep _,(R.const h.price).mul (R.keep r) (h.price.mem d),
    fun _ hi => (R.const (h.cap hi)).mul (R.keep r) ((h.cap hi).mem d)⟩

theorem Over.floors (hp : R.Over D P P') (h : Inputs D) (hf : P.floors D) :
    ∀ᶠ y in L, (P' y).floors D := by
  apply D.finite.eventually_all.mpr
  intro i hi
  exact ((R.const (h.level hi)).mul hp.time ((h.level hi).mem d)).le (hp.height _ hi) (hf i hi)

theorem transfer_step (h : Inputs D) (hc : Rational c) (hp : R.Over D P P')
    (hq : R.Over D Q Q') (hs : Step D d c P Q) :
    ∀ᶠ y in L, Step D (u y) c (P' y) (Q' y) := by
  obtain ⟨b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hs
  have hb := R.keep b
  have hv : ∀ᶠ y in L, ∀ i ∈ D.I, (Q' y).V i =
      max ((P' y).V i) (R.F b y-i*(P' y).p) := by
    apply D.finite.eventually_all.mpr
    intro i hi
    have he := (R.const (h.arg hi)).mul hp.time ((h.arg hi).mem d)
    exact (hq.height _ hi).eq ((hp.height _ hi).max (hb.sub he)) (h₉ _ hi)
  have hs' := hp.cost.add (R.parameter.mul (hp.time.add hb) (own d))
  filter_upwards [R.zero.lt hp.time h₁,(R.const hc).le hb h₂,
      ((R.const h.step).mul hp.time (h.step.mem d)).le hb h₃,
      hb.le ((R.const h.time).mul hp.time (h.time.mem d)) h₄,hb.le hq.time h₅,
      hp.floors h h₆,hs'.le (R.two.mul hp.time (Rational.two.mem d)) h₇,
      hq.cost.eq ((hp.cost.add hb).sub hp.time) h₈,hv] with y g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉
  exact ⟨_,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉⟩

theorem transfer_chain (h : Inputs D) (hc : Rational c) (hp : R.Over D P P')
    (hs : Chain D d c m P Q) :
    ∃ Q', R.Over D Q Q' ∧ ∀ᶠ y in L, Chain D (u y) c m (P' y) (Q' y) := by
  induction hs with
  | nil => exact ⟨P',hp,Eventually.of_forall fun _ => .nil _⟩
  | @snoc _ _ _ Q _ he ih =>
    obtain ⟨T,ht,hu⟩ := ih hp
    obtain ⟨Q',hq⟩ := R.any D Q
    refine ⟨Q',hq,?_⟩
    filter_upwards [hu,transfer_step h hc ht hq he] with _ hh hh'
    exact hh.snoc hh'

end Shift
end Sumsets.Spectra.Alg
