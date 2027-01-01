module

public import ProductCode
public import ProductNull
public import ProductFibreQuestion
public import ProductExact

/-! Critical size along a schedule, allowing countably many closed null exclusions. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory
open scoped Pointwise
variable {r s d z a b : ℝ} {X : Set ℝ}

@[expose] def Suitable (d : ℝ) (A B : Set ℝ) :=
  ∀ z ∈ A*B, ∃ r s : ℕ → ℝ, Schedule z r s ∧ (∀ n, s n*d ≤ 2) ∧
    (∀ x, Track x r → x ∈ A) ∧ (∀ x, Track x s → x ∈ B)

variable {A B : Set ℝ} {K : ℕ → Set ℝ}

theorem local_code (ha : ExponentClass A) (hb : ExponentClass B) (hs : Suitable d A B)
    (hp : z ∈ A*B) (hd : 0 ≤ d) (h₁ : d < 1)
    (hK : ∀ n, IsClosed (K n) ∧ volume (K n) = 0) (c : ℝ) (hc : c ≠ 0) (U : Set ℝ)
    (hu : U ∈ 𝓝 c) :
    ∃ f : Param → ℝ, SmallInverse d f ∧
      ∀ ω, f ω ∈ U ∧ f ω ∈ B ∧ z*f ω ∈ A ∧ f ω ∉ ⋃ n, K n := by
  have hz := class_prod_ne ha hb hp
  obtain ⟨r,s,h,he,hx,hy⟩ := hs z hp
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hu
  let l := min |c| δ / 4
  have hp := abs_pos.mpr hc
  have hl : 0 < l := by unfold l; positivity
  have hc' : 2*l < |c| := by unfold l;linarith [min_le_left |c| δ]
  have hl' : 2*l < δ := by unfold l;linarith [min_le_right |c| δ]
  let D := max 16 (max |z| (1/|z|))
  have hD : 16 ≤ D := le_max_left ..
  have hctl : Control z D := by
    refine ⟨by linarith only [hD],(le_max_left ..).trans (le_max_right ..),?_⟩
    exact (div_le_iff₀ (abs_pos.mpr hz)).mp
      ((le_max_right |z| (1/|z|)).trans (le_max_right ..))
  obtain ⟨X,hX,rfl',hlX⟩ := start hctl hl hc'
    (by linarith [eps_pos 0,h.low 0,h.order 0] : 2 < s 0+eps 0)
    (by linarith [eps_pos 0,h.low 0] : 2 < r 0+eps 0)
  obtain ⟨f,hf,ht⟩ := encode hK hctl h hX hD hd h₁ he
  refine ⟨f,hf,fun ω => ⟨hball ?_,hy _ (ht ω).2.1,hx _ (ht ω).2.2.1,(ht ω).2.2.2⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,← rfl']
  exact (show |f ω-X.c| ≤ 2*X.l from (ht ω).1).trans_lt (by rwa [hlX])

theorem SmallInverse.mul {f : Param → ℝ} (h : SmallInverse d f) (hz : z ≠ 0) :
    SmallInverse d (fun u => z*f u) := by
  have h₀ := abs_pos.mpr hz
  intro u ε hε
  obtain ⟨δ,hδ,hh⟩ := h u (ε * |z|^d) (by positivity)
  refine ⟨|z| *δ,by positivity,?_⟩
  intro v hv
  rw [← mul_sub,abs_mul] at hv ⊢
  rw [Real.mul_rpow h₀.le (abs_nonneg _),← mul_assoc]
  exact hh v (lt_of_mul_lt_mul_left hv h₀.le)

theorem factor_mass (ha : ExponentClass A) (hb : ExponentClass B) (hs : Suitable d A B)
    (hp : z ∈ A*B) (hd : 0 ≤ d) (h₁ : d < 1) (hab : a < b) :
    Survives d (Factors z A B ∩ Ioo a b) ∧ Survives d (Factors z B A ∩ Ioo a b) := by
  have hz := class_prod_ne ha hb hp
  have hne : ∃ c ∈ Ioo a b, c ≠ (0:ℝ) := by
    obtain ⟨c,h₁,h₂⟩ := exists_between hab
    by_cases hc : c = 0
    · obtain ⟨d,h₃,h₄⟩ := exists_between h₂
      exact ⟨d,⟨h₁.trans h₃,h₄⟩,hc ▸ h₃.ne'⟩
    exact ⟨c,⟨h₁,h₂⟩,hc⟩
  obtain ⟨c,hc,hc₀⟩ := hne
  constructor
  · intro K hK
    let L := fun n => (fun x : ℝ => z*x) ⁻¹' K n
    have hL (n : ℕ) : IsClosed (L n) ∧ volume (L n) = 0 := by
      refine ⟨(hK n).1.preimage (continuous_const.mul continuous_id),?_⟩
      simp only [L,Real.volume_preimage_mul_left hz,(hK n).2,mul_zero]
    have hcont : ContinuousAt (fun x : ℝ => z*x) (c/z) :=
      continuousAt_const.mul continuousAt_id
    have hu : Ioo a b ∈ 𝓝 (z*(c/z)) := by
      rw [mul_div_cancel₀ c hz]
      exact isOpen_Ioo.mem_nhds hc
    obtain ⟨f,hf,hx⟩ := local_code ha hb hs hp hd h₁ hL (c/z) (div_ne_zero hc₀ hz) _
      (hcont.preimage_mem_nhds hu)
    refine code_large hd _ ?_ (hf.mul hz)
    intro ω
    obtain ⟨hu,hb',ha',havoid⟩ := hx ω
    refine ⟨⟨⟨ha',?_⟩,hu⟩,?_⟩
    · rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
      exact class_inv hb hb'
    intro hm
    obtain ⟨n,hn⟩ := mem_iUnion.mp hm
    exact havoid (mem_iUnion.mpr ⟨n,hn⟩)
  intro K hK
  have hi : z⁻¹ ∈ A*B := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hp
    exact Set.mem_mul.mpr ⟨_,class_inv ha hx,_,class_inv hb hy,(mul_inv x y).symm⟩
  obtain ⟨f,hf,hx⟩ := local_code ha hb hs hi hd h₁ hK c hc₀ _ (isOpen_Ioo.mem_nhds hc)
  refine code_large hd f ?_ hf
  intro ω
  obtain ⟨hu,hb',ha',havoid⟩ := hx ω
  refine ⟨⟨⟨hb',?_⟩,hu⟩,havoid⟩
  rw [div_eq_mul_inv,← inv_inv z,← mul_inv]
  exact class_inv ha ha'

end Sumsets.MulGrid
