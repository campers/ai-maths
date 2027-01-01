module

public import SpectrumClosedBands

/-! Closedness survives projection of the first-jump parameter, including its zero endpoint. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


theorem closed_cert {X : Type} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (hN : ∀ p, 66822 ≤ x p) (hd : ∀ p, y p ∈ domain) (he : ∀ p, z p ∈ unit)
    (n : ℕ) : IsClosed {p | cert n (x p) (y p) (z p)} := by
  have hc : Continuous (fun p => cOf (x p)) :=
    continuous_const.div (hx.sub continuous_const)
      (fun p => by linarith only [hN p])
  have hq : Continuous (fun p => qOf (x p)) := (hx.sub continuous_const).div_const _
  have hr : Continuous (fun p => residual (cOf (x p)) (y p) (z p) n) :=
    continuousOn_univ.mp (cont_residual hy.continuousOn hz.continuousOn
      (fun p _ => hd p) (fun p _ => he p) hc.continuousOn n)
  have ht : Continuous (fun p => second.Q (y p) (z p) n) :=
    continuousOn_univ.mp (cont_time hy.continuousOn hz.continuousOn
      (fun p _ => hd p) (fun p _ => he p) n)
  have hs : IsClosed {_x : X | 2 ≤ n} := by
    by_cases h : 2 ≤ n <;> simp [h]
  exact (isClosed_eq hr continuous_const).inter
    (((isClosed_eq hz continuous_const).inter
       ((isClosed_le ht hq).inter (isClosed_le hq (continuous_const.mul ht)))).union
       (hs.inter (isClosed_eq ht hq)))

abbrev Base (B : ℝ) := Icc (66822:ℝ) B

@[expose] def point (B : ℝ) (x : Base B) : domain :=
  ⟨dim x,Ioo_subset_Icc_self (all_real _ x.2.1).2.1⟩

@[expose] def sheet (B : ℝ) (n : ℕ) : Set (Base B × domain) :=
  {p | ∃ θ : unit, cert n p.1 p.2 θ}

theorem sheet_closed (B : ℝ) (n : ℕ) : IsClosed (sheet B n) := by
  have : CompactSpace unit := compactSpace_Icc _ _
  let S := {p : (Base B × domain) × unit | cert n p.1.1 p.1.2 p.2}
  have hs : IsClosed S :=
    closed_cert (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))
      (continuous_subtypeVal.comp continuous_snd) (fun p => p.1.1.2.1)
      (fun p => p.1.2.2) (fun p => p.2.2) n
  have he : sheet B n = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨θ,h⟩
      exact ⟨(p,θ),h,rfl⟩
    rintro ⟨⟨p,θ⟩,hp,rfl⟩
    exact ⟨θ,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

end Sumsets.Spectra.IntegerFamily
