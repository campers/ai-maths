module

public import ProductTargets
public import ProductFibreQuestion
public import ProductNull
import all WideTree

/-! Critical measure on the all-scale tree is not σ-finite. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory Pointwise
open Sumsets.Back

variable {r s d z a b : ℝ} {A B : Set ℝ}

theorem large_mono (h : LargeAt d A) (h' : A ⊆ B) : LargeAt d B :=
  fun _ hu => h _ (h'.trans hu)

theorem large_drop (h : LargeAt d A) (h' : μH[d] (A \ B) = 0) : LargeAt d B := by
  intro U hu
  have hv : A ⊆ ⋃ n, U n ∪ (A \ B) := by
    intro x hx
    rcases em (x ∈ B) with he|he
    · obtain ⟨n,hn⟩ := mem_iUnion.mp (hu he)
      exact mem_iUnion.mpr ⟨n,Or.inl hn⟩
    exact mem_iUnion.mpr ⟨0,Or.inr ⟨hx,he⟩⟩
  obtain ⟨n,hn⟩ := h _ hv
  refine ⟨n,top_unique ?_⟩
  simpa only [hn,h',add_zero] using (measure_union_le (μ := μH[d]) (U n) (A \ B))

theorem large_dim (hd : 0 ≤ d) (h : LargeAt d A) : ENNReal.ofReal d ≤ dimH A := by
  obtain ⟨_,ht⟩ := h (fun _ => A) (fun _ hx => mem_iUnion.mpr ⟨0,hx⟩)
  have hu := le_dimH_of_hausdorffMeasure_eq_top (s := A) (d := ⟨d,hd⟩) ht
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨d,hd⟩)).le.trans hu

variable (t : Window) (c : Node) {u v : Param}

theorem window_gain (h : t.digit c u = t.digit c v) :
    2 * (|u.val - v.val| / c.Q^t.b) ≤
      |(t.residual c u).val - (t.residual c v).val| / (t.child c (t.digit c u)).Q^t.b := by
  have hp := c.positive
  have hi := (t.child c (t.digit c u)).positive
  have he : (t.residual c u).val - (t.residual c v).val = t.N c * (u.val - v.val) := by
    rw [mul_sub, ← t.code_eq, ← t.code_eq, h]
    ring
  have hg : 2*(t.child c (t.digit c u)).Q^t.b ≤ (t.N c : ℝ) * c.Q^t.b :=
    (mul_le_mul (by norm_num : (2:ℝ) ≤ 256)
      (Real.rpow_le_rpow hi.le (t.upper c _) t.bpos.le) (by positivity)
      (by norm_num)).trans (t.allowance c)
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t.N c)),← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hg (abs_nonneg (u.val-v.val))]

theorem window_local (n : ℕ) (u : Param) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Param, ∀ x y : ℝ, t.follows c u x → t.follows c v y → |x-y| < δ →
      2^n*(|u.val-v.val|/c.Q^t.b) ≤ 67108864 * |x-y| ^ (t.w/t.b)⁻¹ := by
  induction n generalizing c u with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro v x y hx hy _
    have he := Real.rpow_le_rpow (by positivity) (t.decode_bound c u v hx hy)
      (inv_nonneg.mpr t.loss_pos.le)
    rw [Real.rpow_rpow_inv (by positivity) t.loss_pos.ne',
      Real.mul_rpow (by norm_num) (abs_nonneg _)] at he
    rw [pow_zero,one_mul]
    exact he.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (inv_le_one_of_one_le₀ t.loss_ge_one))
      (by positivity))
  | succ n ih =>
    obtain ⟨δ,hd,hh⟩ := ih (t.child c (t.digit c u)) (t.residual c u)
    have hR := t.Rpos c
    refine ⟨min δ (1/(2*(t.R c)^2)),lt_min hd (by positivity),?_⟩
    intro v x y hx hy h
    have he : t.digit c u = t.digit c v := by
      by_contra hne
      have ha := (t.far c hne).trans (t.separate c hne (hx 1) (hy 1))
      exact (not_lt_of_ge ((div_le_iff₀' (by positivity)).mpr ha)) (lt_min_iff.mp h).2
    have hv : t.follows (t.child c (t.digit c u)) (t.residual c v) y := by
      rw [he]
      exact fun i => hy (i+1)
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (window_gain t c he) (by positivity)).trans
      (hh _ x y (fun i => hx (i+1)) hv (lt_min_iff.mp h).1)

theorem window_large : LargeAt (D t.w t.θ) (t.body root ∩ Exact t.w) := by
  apply large_drop (A := t.body root)
  · rw [t.D_eq]
    choose f hf using t.coded root
    refine code_large (inv_nonneg.mpr t.loss_pos.le) f (fun u => t.follows_in _ (hf u)) ?_
    intro u ε hε
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (67108864/ε) (by norm_num : (1:ℝ) < 2)
    obtain ⟨δ,hδ,hh⟩ := window_local t root n u
    refine ⟨δ,hδ,?_⟩
    intro v hv
    have hb := hh v _ _ (hf u) (hf v) hv
    rw [show root.Q = 1 by simp [root,Node.Q],Real.one_rpow,div_one] at hb
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    rw [← mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hn).le (by positivity))
  apply measure_mono_null _ (window_excess t)
  exact fun _ hz => ⟨hz.1,fun he => hz.2 ⟨hz.1,he⟩⟩

end Sumsets.MulGrid
