module

public import WideSize
public import CoverSize
public import OrderBounds

/-! The exact Hausdorff dimension with approximation at every scale. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal MeasureTheory
namespace Sumsets
open Node

private theorem reduced (d : Node) (a : ℤ) {b : ℕ} (hb : 0 < b) (h : b < d.q) :
    1 / (d.Q * b) ≤ |d.x - (a : ℝ) / b| := by
  have hq := d.positive
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn : d.p * b ≠ a * d.q := by
    intro he
    have hd : (d.q : ℤ) ∣ (d.a * d.q - d.p * d.b) * b := by
      refine ⟨d.a * b - a * d.b, ?_⟩
      linear_combination -d.b * he
    have hd' : d.q ∣ b := by
      rw [← Int.natCast_dvd_natCast]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp d.det with hg | hg <;> simpa [hg] using hd
    exact h.not_ge (Nat.le_of_dvd hb hd')
  apply Cover.gap hq hb'
  intro he
  apply hn
  have he' := (div_eq_div_iff hq.ne' hb'.ne').mp he
  unfold Q at he'
  exact_mod_cast he'

namespace Window

variable (t : Window)

theorem irrational {z : ℝ} (hz : z ∈ t.body root) : Irrational z := by
  rintro ⟨r,he⟩
  have hr : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨d,hd,_,h⟩ := t.at_scale hz hr
  have hs := reduced d r.num r.den_pos (by unfold Q at hd; exact_mod_cast hd)
  rw [← Rat.cast_def,he,abs_sub_comm] at hs
  have hp := d.positive
  have hg := Real.rpow_le_rpow_of_exponent_le d.one t.order.le
  rw [Real.rpow_two] at hg
  have ht : d.Q * r.den < 64 * d.Q ^ t.w := by
    nlinarith only [hg,mul_lt_mul_of_pos_left hd hp,sq_nonneg d.Q]
  exact (hs.trans h).not_gt (one_div_lt_one_div_of_lt (by positivity) ht)

theorem D_eq : D t.w t.θ = (t.w/t.b)⁻¹ := by
  have ht := sub_pos.mpr t.large
  rw [D, ← t.bal,mul_div_cancel_right₀ _ ht.ne', inv_div]

theorem constraint : 1 ≤ 4096*t.A := by linarith [t.scale]

theorem dimension : dimH (t.body root) = ENNReal.ofReal (D t.w t.θ) := by
  have hu := Cover.upper t.order t.rate t.constraint
  refine le_antisymm ((dimH_mono (fun _ hz => t.scales hz)).trans hu) ?_
  rw [t.D_eq]
  let d : ℝ≥0 := ⟨(t.w/t.b)⁻¹,inv_nonneg.mpr t.loss_pos.le⟩
  exact (ENNReal.ofReal_coe_nnreal (p := d)).le.trans
    (le_dimH_of_hausdorffMeasure_eq_top (d := d) (t.mass root))

theorem witness : Witness t.w t.θ (4096*t.A) (t.body root) := by
  refine ⟨t.constraint,t.compact_body root,fun _ hz => ⟨t.irrational hz,t.scales hz⟩,?_,
    t.dimension,matching _ _ _ _ t.order t.large.le t.constraint (fun _ => t.scales),?_⟩
  · rw [t.D_eq]
    exact t.mass root
  intro he z hz
  apply endpoint_exact t.order _ (t.irrational hz)
  rw [← he]
  exact ⟨_,t.constraint,t.scales hz⟩

end Window

theorem family : Family := by
  intro w θ hw hθ
  obtain ⟨t,rfl,rfl,_⟩ := Window.existence hw hθ
  exact ⟨_,_,t.witness⟩

theorem scale_upper {w θ : ℝ} (hw : 2 < w) (hθ : w-1 ≤ θ) :
    dimH (AllScales w θ) ≤ ENNReal.ofReal (D w θ) := by
  have h : AllScales w θ ⊆ ⋃ n : ℕ, {z | Scales z w θ (n+1)} := by
    rintro z ⟨C,_,hz⟩
    obtain ⟨n,hn⟩ := exists_nat_gt C
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    intro T ht
    obtain ⟨q,hq,h₁,h₂⟩ := hz T ht
    have hp := zero_lt_one.trans_le ht
    exact ⟨q,hq,h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),h₂⟩
  apply (dimH_mono h).trans
  rw [dimH_iUnion]
  exact iSup_le fun _ => Cover.upper hw hθ (by simp)

theorem spectrum : Spectrum := by
  intro w θ hw _
  refine ⟨fun h _ hz => slow hw h hz,?_,?_⟩
  · intro h
    obtain ⟨C,F,hc,_,hf,hm,hd,_⟩ := family w θ hw h
    have hs : F ⊆ AllScales w θ := fun _ hz => ⟨C,hc,(hf _ hz).2⟩
    exact ⟨le_antisymm (scale_upper hw h) (hd.ge.trans (dimH_mono hs)),
      top_unique (hm.ge.trans (measure_mono hs))⟩
  · intro h
    rw [h]
    exact fun _ => endpoint_exact hw

end Sumsets
