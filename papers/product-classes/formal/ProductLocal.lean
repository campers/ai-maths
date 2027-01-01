module

public import ProductIteration
public import ProductNecessity
public import ProductQuestion

/-! Local representations. The two infinite endpoints can use the same construction. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

open scoped Pointwise
variable {A B : Set ℝ} {r s z : ℝ}

theorem class_irrational (h : ExponentClass A) {x : ℝ} (hx : x ∈ A) : Irrational x := by
  rcases h with ⟨r,hr,rfl⟩|rfl
  · rw [← finite_agreement hr] at hx
    exact hx.1
  exact Liouville.irrational hx

theorem class_inv (h : ExponentClass A) {x : ℝ} (hx : x ∈ A) : x⁻¹ ∈ A := by
  rcases h with ⟨r,hr,rfl⟩|rfl
  · rw [← finite_agreement hr] at hx ⊢
    exact inv_order hr hx
  exact inv_liouville hx

theorem class_prod_ne (ha : ExponentClass A) (hb : ExponentClass B)
    (h : z ∈ A*B) : z ≠ 0 := by
  obtain ⟨y,hy,x,hx,rfl⟩ := Set.mem_mul.mp h
  exact mul_ne_zero (class_irrational ha hy).ne_zero (class_irrational hb hx).ne_zero

@[expose] def Dilation (z : ℝ) (A B : Set ℝ) : Prop :=
  ∀ c : ℝ, c ≠ 0 → ∀ U ∈ 𝓝 c, ∃ f : (ℕ → Bool) → ℝ, Function.Injective f ∧
    ∀ ω, f ω ∈ U ∧ f ω ∈ B ∧ z*f ω ∈ A

theorem Schedule.dilate {u v : ℕ → ℝ} (h : Schedule z u v) (hz : z ≠ 0)
    (h₁ : ∀ x, Track x u → x ∈ A) (h₂ : ∀ x, Track x v → x ∈ B) :
    Dilation z A B := by
  intro c hc U hu
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hu
  let l := min |c| δ / 4
  have hp := abs_pos.mpr hc
  have hl : 0 < l := by unfold l; positivity
  have hc' : 2*l < |c| := by unfold l;linarith [min_le_left |c| δ]
  have hl' : 2*l < δ := by unfold l;linarith [min_le_right |c| δ]
  let D := max 1 (max |z| (1/|z|))
  have hd : Control z D := by
    refine ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),?_⟩
    exact (div_le_iff₀ (abs_pos.mpr hz)).mp
      ((le_max_right |z| (1/|z|)).trans (le_max_right ..))
  obtain ⟨X,hX,rfl',hlX⟩ := start hd hl hc'
    (by linarith [eps_pos 0,h.low 0,h.order 0] : 2 < v 0+eps 0)
    (by linarith [eps_pos 0,h.low 0] : 2 < u 0+eps 0)
  obtain ⟨f,hf,ht⟩ := branch hd h hX
  refine ⟨f,hf,fun ω => ⟨hball ?_,h₂ _ (ht ω).2.1,h₁ _ (ht ω).2.2⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,← rfl']
  exact (show |f ω-X.c| ≤ 2*X.l from (ht ω).1).trans_lt (by rwa [hlX])

theorem finite_dilation (hr : 2 ≤ r) (hs : r ≤ s) (hz : z ≠ 0)
    (h : z ∉ Obstruction r s) : Dilation z (Exact r) (Exact s) := by
  have h' : Schedule z (fun _ => r) (fun _ => s) :=
    ⟨fun _ => hr,fun _ => hs,monotone_const,monotone_const,fun _ => h⟩
  rw [← finite_agreement hr,← finite_agreement (hr.trans hs)]
  exact h'.dilate hz (fun _ hh => hh.finite) (fun _ hh => hh.finite)

theorem infinite_dilation (hr : 2 ≤ r) (hz : z ≠ 0) (h : z ∉ ObstructionInf r) :
    Dilation z (Exact r) {x | Liouville x} := by
  let v := fun n : ℕ => r+n
  have hv : Monotone v := fun _ _ h => add_le_add le_rfl (Nat.cast_le.mpr h)
  have ht : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ v n from le_add_of_nonneg_left
      (by linarith)) tendsto_natCast_atTop_atTop
  have h' : Schedule z (fun _ => r) v := by
    refine ⟨fun _ => hr,fun n => le_add_of_nonneg_right (Nat.cast_nonneg _),monotone_const,hv,?_⟩
    rintro n ⟨t,K,h₁,h₂,_,h₃⟩
    exact h ⟨t,K,h₁,h₂,h₃⟩
  rw [← finite_agreement hr]
  exact h'.dilate hz (fun _ hh => hh.finite) (fun _ hh => hh.infinite ht)

theorem both_dilation (hz : z ≠ 0) : Dilation z {x | Liouville x} {x | Liouville x} := by
  let v := fun n : ℕ => 2+(n:ℝ)
  have hv : Monotone v := fun _ _ h => add_le_add le_rfl (Nat.cast_le.mpr h)
  have ht : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ v n from le_add_of_nonneg_left
      (by norm_num)) tendsto_natCast_atTop_atTop
  have h' : Schedule z v v := by
    refine ⟨fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _),fun _ => le_rfl,hv,hv,?_⟩
    rintro n ⟨t,K,h₁,h₂,h₃,_⟩
    unfold v at *
    nlinarith
  exact h'.dilate hz (fun _ hh => hh.infinite ht) (fun _ hh => hh.infinite ht)

theorem Dilation.mem (h : Dilation z A B) (hb : ExponentClass B) : z ∈ A*B := by
  obtain ⟨f,_,hf⟩ := h 1 one_ne_zero univ univ_mem
  obtain ⟨_,h₁,h₂⟩ := hf (fun _ => false)
  exact Set.mem_mul.mpr ⟨_,h₂,_,class_inv hb h₁,
    mul_inv_cancel_right₀ (class_irrational hb h₁).ne_zero _⟩

theorem Dilation.swap (h : Dilation z A B) (hz : z ≠ 0)
    (ha : ExponentClass A) (hb : ExponentClass B) : Dilation z B A := by
  intro c hc U hu
  let g : ℝ → ℝ := fun x => (z*x)⁻¹
  let d := c⁻¹ / z
  have hd : d ≠ 0 := div_ne_zero (inv_ne_zero hc) hz
  have hg : g d = c := by unfold g d; rw [mul_div_cancel₀ _ hz,inv_inv]
  have hcont : ContinuousAt g d :=
    (continuousAt_const.mul continuousAt_id).inv₀ (mul_ne_zero hz hd)
  obtain ⟨f,hf,hx⟩ := h d hd _ (hcont.preimage_mem_nhds (hg.symm ▸ hu))
  refine ⟨g ∘ f,(inv_injective.comp (mul_right_injective₀ hz)).comp hf,?_⟩
  intro ω
  obtain ⟨hu,hb',ha'⟩ := hx ω
  refine ⟨hu,class_inv ha ha',?_⟩
  change z*(z*f ω)⁻¹ ∈ B
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  exact class_inv hb hb'

theorem Dilation.many (h : Dilation z A B) (hz : z ≠ 0)
    (hb : ExponentClass B) : ManyFactors z A B := by
  intro a b hab
  have hne : ∃ c ∈ Ioo a b, c ≠ (0:ℝ) := by
    obtain ⟨c,h₁,h₂⟩ := exists_between hab
    by_cases hc : c = 0
    · obtain ⟨d,h₃,h₄⟩ := exists_between h₂
      exact ⟨d,⟨h₁.trans h₃,h₄⟩,hc ▸ h₃.ne'⟩
    exact ⟨c,⟨h₁,h₂⟩,hc⟩
  obtain ⟨c,hc,hc₀⟩ := hne
  have hcont : ContinuousAt (fun x : ℝ => z*x) (c/z) :=
    continuousAt_const.mul continuousAt_id
  have hu : Ioo a b ∈ 𝓝 (z*(c/z)) := by
    rw [mul_div_cancel₀ c hz]
    exact isOpen_Ioo.mem_nhds hc
  obtain ⟨f,hf,hx⟩ := h (c/z) (div_ne_zero hc₀ hz) _ (hcont.preimage_mem_nhds hu)
  refine ⟨(fun x => z*x) ∘ f,(mul_right_injective₀ hz).comp hf,?_⟩
  intro ω
  obtain ⟨hu,hb',ha'⟩ := hx ω
  refine ⟨hu,ha',?_⟩
  change z/(z*f ω) ∈ B
  rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  exact class_inv hb hb'

end Sumsets.MulGrid
