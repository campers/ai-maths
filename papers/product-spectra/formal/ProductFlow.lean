module

public import ProductDistance

/-! Read a parameter through one step. Either the digit is separated or the scaled error halves. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

variable {d ν D l P : ℝ} {X : Box}

abbrev Route := Param → Box × Param

@[expose] def cost (d : ℝ) (X : Box) (u v : Param) := X.l^d * |u.val-v.val|

@[expose] def Flow (d : ℝ) (X : Box) (f : Route) :=
  ∀ u, ∃ δ : ℝ, 0 < δ ∧ ∀ v, ∀ x ∈ (f u).1.body, ∀ y ∈ (f v).1.body,
    (δ ≤ |x-y| ∧ cost d X u v ≤ 8388608 * |x-y|^d) ∨
    ((f u).1 = (f v).1 ∧ 2 * cost d X u v ≤ cost d (f u).1 (f u).2 (f v).2)

theorem gain (hl : 0 < l) (hD : 0 < D) (h : ν*d < 2) :
    ∀ᶠ P : ℝ in atTop, 2*l^d ≤ (l*P^2/524288)*(half P ν/D)^d := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop (2*l^d*(2*D)^d*524288/l))
  filter_upwards [hh,eventually_gt_atTop 0] with P he hp
  change _ ≤ P^(2-ν*d) at he
  rw [Real.rpow_sub hp,Real.rpow_two,Real.rpow_mul hp.le] at he
  rw [show half P ν/D = 1/(2*D*P^ν) by unfold half; ring, Real.div_rpow (by norm_num)
    (by positivity), Real.one_rpow, Real.mul_rpow (by positivity) (by positivity)]
  field_simp at he ⊢
  linarith only [he]

theorem radix (hl : 0 < X.l) (hp : 1 ≤ P) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (s : Finset ℚ) (a : ℝ)
    (hs : ∀ q ∈ s, ∃ i ∈ Region P a (X.l/4), (i.2:ℝ)/i.1 = (q:ℝ))
    (hh : X.l*P^2/524288 ≤ s.card) (hN : 0 < s.card) (Y : Fin s.card → Box)
    (hr : ∀ i, ∀ x ∈ (Y i).body, |x-loc s i| ≤ 1/(16*P^2))
    (hg : ∀ i, 2*X.l^d ≤ s.card*(Y i).l^d) :
    Flow d X (fun u => (Y (chooseDigit hN u), rest hN u)) := by
  have hp₀ := zero_lt_one.trans_le hp
  intro u
  refine ⟨1/(8*P^2),by positivity,?_⟩
  intro v x hx y hy
  dsimp only
  by_cases he : chooseDigit hN u = chooseDigit hN v
  · right
    refine ⟨by rw [he],?_⟩
    unfold cost
    rw [← unsplit hN u v he,← mul_assoc,← mul_assoc,mul_comm ((Y _).l ^ d)]
    exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)
  left
  have h₁ := separated hp hs he (hr _ x hx) (hr _ y hy)
  refine ⟨(div_le_iff₀' (by positivity)).mpr ((apart he).trans h₁),?_⟩
  have h₂ := (split hN u v he).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have h₃ : X.l*|u.val-v.val| ≤ 8388608*|x-y| := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp₀)
    linarith only [h₂,mul_le_mul_of_nonneg_right hh (abs_nonneg (u.val-v.val))]
  have h₄ := Real.rpow_le_rpow (by positivity) h₃ hd
  rw [Real.mul_rpow hl.le (by positivity),Real.mul_rpow (by norm_num) (by positivity)] at h₄
  apply le_trans _ (h₄.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) hd') (by positivity)))
  exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one
    (abs_nonneg _) (unit_bound u v) hd') (by positivity)

@[expose] def revertRoute (z : ℝ) (f : Route) : Route :=
  fun u => (flip (f u).1 z⁻¹,(f u).2)

theorem cost_flip {z : ℝ} (hl : 0 < X.l) (u v : Param) :
    cost d (flip X z) u v = |z|^d * cost d X u v := by
  simp only [flip,cost,Real.mul_rpow (abs_nonneg _) hl.le,mul_assoc]

theorem Flow.revert {z : ℝ} {f : Route} (hz : z ≠ 0) (hl : 0 < X.l)
    (hy : ∀ u, 0 < (f u).1.l) (h : Flow d (flip X z) f) :
    Flow d X (revertRoute z f) := by
  have hp := abs_pos.mpr hz
  have hd : 0 < |z|^d := by positivity
  have hm u x (hx : x ∈ (revertRoute z f u).1.body) : z*x ∈ (f u).1.body := by
    rwa [← flip_flip (f u).1 (inv_ne_zero hz),inv_inv,mem_flip hz]
  intro u
  obtain ⟨δ,hδ,hh⟩ := h u
  refine ⟨δ/|z|,by positivity,?_⟩
  intro v x hx y he
  specialize hh v _ (hm u x hx) _ (hm v y he)
  rw [← mul_sub,abs_mul,Real.mul_rpow hp.le (abs_nonneg _),cost_flip hl] at hh
  rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [mul_left_comm] at h₂
    exact Or.inl ⟨(div_le_iff₀' hp).mpr h₁,le_of_mul_le_mul_left h₂ hd⟩
  right
  simp only [revertRoute]
  refine ⟨by rw [h₁],?_⟩
  apply le_of_mul_le_mul_left _ hd
  rw [mul_left_comm,← cost_flip (show 0 < (flip (f u).1 z⁻¹).l from
    mul_pos (abs_pos.mpr (inv_ne_zero hz)) (hy u))]
  simpa only [show flip (flip (f u).1 z⁻¹) z = (f u).1 by
    simpa only [inv_inv] using flip_flip (f u).1 (inv_ne_zero hz)] using h₂

@[expose] def join (f : Route) (g : Box → Route) : Route :=
  fun u => g (f u).1 (f u).2

theorem Flow.join {f : Route} {g : Box → Route}
    (hf : Flow d X f) (hg : ∀ u, Flow d (f u).1 (g (f u).1))
    (hl : ∀ u, 0 < (f u).1.l) (hn : ∀ u v, (g (f u).1 v).1.body ⊆ (f u).1.body) :
    Flow d X (MulGrid.join f g) := by
  intro u
  obtain ⟨δ,hδ,h₁⟩ := hf u
  obtain ⟨ε,hε,h₂⟩ := hg u (f u).2
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro v x hx y hy
  rcases h₁ v _ (hn u _ hx) _ (hn v _ hy) with ⟨he,hb⟩ | ⟨he,hb⟩
  · exact Or.inl ⟨(min_le_left _ _).trans he,hb⟩
  simp only [MulGrid.join] at hx hy ⊢
  rw [← he] at hy ⊢
  rcases h₂ (f v).2 x hx y hy with ⟨ha,hc⟩ | ⟨ha,hc⟩
  · exact Or.inl ⟨(min_le_right _ _).trans ha,by linarith only [hb,hc,show 0 ≤ |x-y|^d by positivity]⟩
  have hp := hl u
  have hg' : 0 ≤ cost d (f u).1 (f u).2 (f v).2 := by unfold cost; positivity
  exact Or.inr ⟨ha,by linarith only [hb,hc,hg']⟩

end Sumsets.MulGrid
