module

public import SpectrumDiscount
public import SpectrumTest

/-! The upper endpoint cannot be transcendental, because the finite test would remain feasible above it. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t i j r p : ℝ} {P Q B : Entry} {m n : ℕ} {D : Data} {L : Filter ℝ} {u f g : ℝ → ℝ} {R : Shift d L u}


theorem Shift.trip (R : Shift d L u) (h : Inputs D) (hd : 0 < d)
    (hw : Permit D d D.W) (hj : j ∈ D.I) (hs : Trip D d j) :
    ∀ᶠ y in L, Trip D (u y) j := by
  obtain ⟨Q,t,hq,ht,hp,he⟩ := choose_terminal h hd hw hj hs
  obtain ⟨Q',hq',hu⟩ := transfer R h hj hq
  have hb : 2-d*(1+t) ∈ K d := (K d).sub_mem (Rational.two.mem d)
    ((K d).mul_mem (own d) ((K d).add_mem (K d).one_mem ht))
  have hh := R.two.sub (R.parameter.mul (R.one.add (R.keep t)) (own d))
  filter_upwards [hu,R.permit h hp ht (R.keep t),hq'.cost.le (hh.mul hq'.time hb) he]
    with y hy hv hl
  exact route_iff.mpr ⟨Q' y,_,hy,hv,hl⟩

theorem persistence : Persistence := by
  intro D d h hd hc hs
  let R := moving hc
  apply (R.endpoints h hs.1).and
  apply D.finite.eventually_all.mpr
  intro j hj
  by_cases he : 0 < D.a j
  · exact (R.trip h hd hs.1.1 hj (hs.2 _ hj he)).mono fun _ hh _ => hh
  exact Eventually.of_forall fun _ hh => (he hh).elim

theorem algebraic (h : Inputs D) (he : D.E.Nonempty) : IsAlgebraic ℚ (dimH D.E).toReal := by
  let d := (dimH D.E).toReal
  have hn : 0 ≤ d := ENNReal.toReal_nonneg
  have hf := Real.dimH_ne_top D.E
  have heq : ENNReal.ofReal d = dimH D.E := ENNReal.ofReal_toReal hf
  rcases hn.eq_or_lt with h₀|hd
  · rw [← show 0 = (dimH D.E).toReal from h₀]
    exact isAlgebraic_zero
  by_contra hc
  have ht := (finite_test D d hn).mp ⟨he,heq.le⟩
  obtain ⟨y,hy,hy'⟩ := ((show ∀ᶠ y in 𝓝[>] d, d < y from self_mem_nhdsWithin).and
    ((persistence D d h hd hc ht).filter_mono (nhdsWithin_le_nhds (s:=Ioi d)))).exists
  have hp : d < y := hy
  have hl := ((finite_test D y (hn.trans hp.le)).mpr hy').2
  exact ((ENNReal.ofReal_lt_ofReal_iff (hd.trans hp)).mpr hp).not_ge (hl.trans_eq heq.symm)

end Sumsets.Spectra.Alg
