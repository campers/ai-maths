module

public import CharacterAverage
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public noncomputable section

/-!
# Haar limit for continuous tests of finitely many prime phases
-/

namespace MaxOrder
open MeasureTheory UnitAddTorus Filter Topology
open scoped Real

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι] {v : ι → ℝ}

lemma torus_integrable (f : C(UnitAddTorus ι, ℂ)) :
    Integrable f volume :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Fintype ι] in
lemma flow_integrable (v : ι → ℝ) (f : C(UnitAddTorus ι, ℂ)) (a b : ℝ) :
    IntervalIntegrable (fun z ↦ f (flow v z)) volume a b :=
  (f.continuous.comp continuous_flow).intervalIntegrable a b

lemma average_span (hv : LinearIndependent ℚ v) (a : ℝ → ℝ)
    {f : C(UnitAddTorus ι, ℂ)} (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    Tendsto (fun t ↦ average v f (a t) t) atTop (𝓝 (∫ x, f x)) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k, rfl⟩ := h
    exact character_average hv a k
  | zero => simp [average]
  | add f g _ _ hf hg =>
    simp only [average, add_apply, integral_add (torus_integrable f) (torus_integrable g),
      intervalIntegral.integral_add (flow_integrable v f _ _) (flow_integrable v g _ _),
      add_div]
    exact hf.add hg
  | smul b f _ hf =>
    simp only [average, smul_apply, smul_eq_mul, integral_const_mul,
      intervalIntegral.integral_const_mul, mul_div_assoc]
    exact hf.const_mul b

omit [Fintype ι] in
lemma average_dist (v : ι → ℝ) (f g : C(UnitAddTorus ι, ℂ)) {a t : ℝ} (ht : 0 < t) :
    dist (average v f a t) (average v g a t) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, average, average, ← sub_div,
    ← intervalIntegral.integral_sub (flow_integrable v f _ _) (flow_integrable v g _ _),
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := a+t) (f := fun z ↦ f (flow v z) - g (flow v z))
    (fun z _ ↦ (f-g).norm_coe_le_norm (flow v z))
  simpa [add_sub_cancel_left, abs_of_pos ht] using hb

lemma haar_dist (f g : C(UnitAddTorus ι, ℂ)) :
    dist (∫ x, f x) (∫ x, g x) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (torus_integrable f) (torus_integrable g)]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := volume) (f := fun x ↦ f x - g x) (.of_forall fun x ↦ (f-g).norm_coe_le_norm x)

theorem torus_average (hv : LinearIndependent ℚ v) (a : ℝ → ℝ)
    (f : C(UnitAddTorus ι, ℂ)) :
    Tendsto (fun t ↦ average v f (a t) t) atTop (𝓝 (∫ x, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htop : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure :=
    by rw [span_mFourier_closure_eq_top]; trivial
  change f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := ι)))) :
    Set C(UnitAddTorus ι, ℂ)) at htop
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp htop (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (average_span hv a hg) (ε/3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with t htg ht
  refine lt_of_le_of_lt (dist_triangle _ (average v g (a t) t) _) ?_
  have hs := average_dist v f g (a := a t) ht
  have hi := haar_dist g f
  rw [dist_comm g f] at hi
  have hu := dist_triangle (average v g (a t) t) (∫ x, g x) (∫ x, f x)
  linarith

/-- Logarithmic prime periods. The external input is stated explicitly.
The product measure is normalized, independently at each prime. -/
theorem prime_average (h : PrimeLogInput) (p : ι → Nat.Primes)
    (hp : Function.Injective p) (a : ℝ → ℝ) (f : C(UnitAddTorus ι, ℂ)) :
    Tendsto (fun t : ℝ ↦ (∫ z in a t..(a t + t),
      f (fun i ↦ ↑(z / Real.log ((p i).val : ℝ)))) / (t : ℂ))
      atTop (𝓝 (∫ x, f x ∂Measure.pi (fun _ : ι ↦ AddCircle.haarAddCircle))) := by
  have he (z : ℝ) :
      (fun i ↦ (↑(z / Real.log ((p i).val : ℝ)) : UnitAddCircle)) =
        flow ((fun q : Nat.Primes ↦ (Real.log (q.val : ℝ))⁻¹) ∘ p) z := by
    funext i
    simp [flow, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  exact torus_average ((prime_frequencies h).comp p hp) a f


/-- The limit factors for a product of continuous single-prime tests. -/
theorem prime_product (h : PrimeLogInput) (p : ι → Nat.Primes)
    (hp : Function.Injective p) (a : ℝ → ℝ) (f : ι → C(UnitAddCircle, ℂ)) :
    Tendsto (fun t : ℝ ↦ (∫ z in a t..(a t + t),
      ∏ i, f i ↑(z / Real.log ((p i).val : ℝ))) / (t : ℂ))
      atTop (𝓝 (∏ i, ∫ x, f i x ∂AddCircle.haarAddCircle)) := by
  let F : C(UnitAddTorus ι, ℂ) := ⟨fun x ↦ ∏ i, f i (x i), by fun_prop⟩
  have he : (∫ x, F x) = ∏ i, ∫ x, f i x ∂AddCircle.haarAddCircle :=
    integral_fintype_prod_volume_eq_prod (E := fun _ : ι ↦ UnitAddCircle)
      (fun i ↦ ⇑(f i))
  rw [← he]
  exact prime_average h p hp a F

end MaxOrder
