module

public import SpectrumShift

/-! Perturb only the terminal cost per unit time, while keeping d fixed. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t : ℝ}


/-- If a ratio x/p is outside K, a K-linear change fixing p can move it freely. -/
theorem direction (hp : 0 < b) (hx : x/b ∉ K d) :
    ∃ A : ℝ →ₗ[K d] ℝ, A b = 0 ∧ A x = b := by
  let B := Module.Basis.ofVectorSpace (K d) ℝ
  have hb : B.repr b ≠ 0 := by rw [ne_eq,map_eq_zero_iff B.repr B.repr.injective]; exact hp.ne'
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hb
  let φ := B.coord i
  have he : φ b ≠ 0 := hi
  let ψ : ℝ →ₗ[K d] ℝ :=
    { toFun := fun z => z - (((φ z / φ b : K d) : ℝ))*b
      map_add' := by
        intro u v
        rw [map_add,add_div]
        change u+v-((↑(φ u / φ b):ℝ)+↑(φ v / φ b))*b = _
        ring
      map_smul' := by
        intro r z
        rw [map_smul,smul_eq_mul,mul_div_assoc]
        change (r:ℝ)*z - ((r:ℝ)*↑(φ z / φ b))*b = (r:ℝ)*(z-↑(φ z/φ b)*b)
        ring }
  have h₁ : ψ b = 0 := by
    change b-↑(φ b / φ b)*b = (0:ℝ)
    rw [div_self he]; simp
  have h₂ : ψ x ≠ 0 := by
    intro h
    change x-↑(φ x / φ b)*b = (0:ℝ) at h
    exact hx ((div_eq_iff hp.ne').mpr (sub_eq_zero.mp h) ▸
      (φ x/φ b : K d).property)
  refine ⟨(b/ψ x) • ψ,?_,?_⟩
  · simp [h₁]
  simp only [LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h₂]

theorem alter (hp : 0 < b) (hx : x/b ∉ K d) :
    ∃ R : Shift d (𝓝 (x/b)) (fun _ => d), ∀ y, R.F x y = y*R.F b y := by
  obtain ⟨A,ha,hb⟩ := direction hp hx
  let R : Raw d (𝓝 (x/b)) (fun _ => d) :=
    { A := fun z y => z+(y-x/b)*A z
      coeff := fun r _ => r
      near := fun z => by
        have h : Tendsto (fun y => y) (𝓝 (x/b)) (𝓝 (x/b)) := tendsto_id
        simpa only [sub_self,zero_mul,add_zero] using
          (((h.sub_const (x/b)).mul_const (A z)).const_add z)
      fixed := fun _ _ => Eventually.of_forall fun _ => rfl
      add := fun u v => Eventually.of_forall fun y => by rw [map_add];ring
      mul := fun r z => Eventually.of_forall fun y => by
        have he : A (r*z) = (r:ℝ)*A z := A.map_smul r z
        rw [he];ring
      moves := Eventually.of_forall fun _ => rfl }
  refine ⟨R.norm, fun y => ?_⟩
  change (x+(y-x/b)*A x)/R.A 1 y = y*((b+(y-x/b)*A b)/R.A 1 y)
  rw [← mul_div_assoc,ha,hb,mul_zero,add_zero,sub_mul,div_mul_cancel₀ _ hp.ne']
  ring

end Sumsets.Spectra.Alg
