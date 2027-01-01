module

public import SpectrumFirstStep
public import SpectrumQuadraticRoot
public import SpectrumTripleCriterion

/-! A certificate for a rational third prescription giving algebraic degree exactly two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Degrees
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Polynomial


theorem limits_one {F : Three.Family} {d c : ℝ} (H : Limits F d c)
    (he : A F * (V F d - (1+F.z)*(d*U F d)) = c * V F d * U F d) :
    Three.Window F d c 1 := by
  have h₀ : 0 < F.P d 1 :=
    pos_of_mul_pos_left (H.time.symm ▸ H.positive) H.wp.le
  have hl : F.ell < F.R d 1 := by
    apply lt_of_mul_lt_mul_right _ H.ap.le
    rw [H.stretch,mul_comm]; exact H.room
  have hr := (zero_lt_one.trans H.basic.2.2.1).trans hl
  have heq : F.t d 1-F.z = c*F.R d 1 := by
    apply mul_right_cancel₀ (mul_pos H.ap H.positive).ne'
    linarith only [he,congrArg (A F * ·) H.terminal,
      congrArg (fun u => c*u*U F d) H.stretch]
  have hp : F.g/c ≤ F.ell*F.P d 1 := by
    rw [div_le_iff₀ H.cp]
    apply le_of_mul_le_mul_right _ H.wp
    linarith only [H.late,congrArg (fun z => c*F.ell*z) H.time]
  refine ⟨H.family,le_rfl,H.lo,H.hi,sub_pos.mp (heq.symm ▸ mul_pos H.cp hr),?_,
    (eq_div_iff hr.ne').mpr heq.symm,?_,hp,hp.trans_lt (mul_lt_mul_of_pos_right hl h₀)⟩
  · apply le_of_mul_le_mul_right _ H.ap
    linarith only [H.beyond,congrArg (fun z => z*(d*A F)) heq,congrArg (c * ·) H.stretch]
  rw [le_div_iff₀ H.cp]
  apply le_of_mul_le_mul_right _ H.wp
  linarith only [H.early,congrArg (c * ·) H.time]

theorem root_dimension {F : Three.Family} {c l u : ℝ} {a b k : ℚ} {N : ℕ} (hl : l < u)
    (h₁ : 0 < (a:ℝ)*l^2-b*l+k) (h₂ : (a:ℝ)*u^2-b*u+k < 0)
    (hk : k ≠ 0) (hd : (b:ℝ)^2-4*a*k = N) (hn : ¬ IsSquare N)
    (hw : ∀ x ∈ Ioo l u, (a:ℝ)*x^2-b*x+k = 0 → Three.Window F x c 1) :
    Two (F.E c) a b k l u := by
  obtain ⟨x,hx,he⟩ := crossing hl h₁ h₂
  have H := hw x hx he
  have hi := irrational_root hd hn he
  exact ⟨H.size.1,x,hx,H.size.2,he,hi,degree_two hk he hi,fun _ _ h => H.local_size h⟩

end Sumsets.Spectra.Degrees
