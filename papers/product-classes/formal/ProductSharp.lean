module

public import ProductSharpQuestion
public import ProductProblem

/-! Sharpness of the uniform bound by a direct construction, before exact sumset membership. -/

public section
open Set Filter
open scoped Topology ENNReal MeasureTheory Pointwise
namespace Sumsets.MulGrid

variable {r w θ t z C : ℝ}

/-- Apply the window hypothesis at T = P^(t/(w-t)).
The extra unit in the exponent absorbs the constant C for large P. -/
theorem scales_blocks (ht : 0 < t) (hw : t < w) (h : Scales z w θ C) :
    Blocks z t (1+t/(w-t)*θ) := by
  have hp := sub_pos.mpr hw
  have ht' := div_pos ht hp
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop C] with P hP hc
  have h₀ := zero_lt_one.trans_le hP
  obtain ⟨q,hq,hu,p,he⟩ := h _ (Real.one_le_rpow hP ht'.le)
  have h₁ : 0 < (q:ℝ) := lt_trans (by positivity) hq
  let b := Rat.divInt p q
  have hd : (b.den:ℝ) ≤ q := by
    have hq' : 0 < q := by exact_mod_cast h₁
    exact_mod_cast Nat.le_of_dvd hq' (Int.natCast_dvd_natCast.mp (Rat.den_dvd p q))
  refine ⟨b,hd.trans (hu.trans ?_),?_⟩
  · rw [Real.rpow_add h₀,Real.rpow_one,Real.rpow_mul h₀.le]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have htq := Real.rpow_le_rpow (by positivity) hq.le hp.le
  rw [← Real.rpow_mul h₀.le,div_mul_cancel₀ _ hp.ne'] at htq
  have htq' : (P*b.den)^t ≤ (q:ℝ)^w := by
    calc
      _ ≤ (P*(q:ℝ))^t := Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hd h₀.le) ht.le
      _ = P^t*(q:ℝ)^t := Real.mul_rpow h₀.le h₁.le
      _ ≤ (q:ℝ)^(w-t)*(q:ℝ)^t := mul_le_mul_of_nonneg_right htq (by positivity)
      _ = (q:ℝ)^w := by rw [← Real.rpow_add h₁,sub_add_cancel]
  have hb : (b:ℝ) = (p:ℝ)/q := by simp only [b,Rat.cast_divInt,Int.cast_natCast]
  rw [hb]
  exact he.trans (one_div_le_one_div_of_le (by have := Back.pos b; positivity) htq')

theorem compact_tail : CompactTail := by
  intro r hr d hd hl
  have hr₀ : 0 < r := by linarith
  obtain ⟨w,hw,hu⟩ := exists_between (show r < 2/d from
    (lt_div_iff₀ hd).mpr (by rw [mul_comm];exact (lt_div_iff₀ hr₀).mp hl))
  have hw₀ := hr₀.trans hw
  have hp : 0 < 2-w*d := sub_pos.mpr ((lt_div_iff₀ hd).mp hu)
  obtain ⟨θ,hθ,hg⟩ := exists_gt (max (w-1) ((w-w*d)/(2-w*d))) |>.imp fun _ h => max_lt_iff.mp h
  have hθ₀ : 1 < θ := by linarith
  have hD : d < D w θ := by
    rw [D,lt_div_iff₀ hw₀, lt_div_iff₀ (by linarith : 0 < θ-1)]
    linarith only [(div_lt_iff₀ hp).mp hg]
  obtain ⟨t,ht,ht'⟩ := exists_between hw
  have ht₀ := hr₀.trans ht
  let K := 1+t/(w-t)*θ
  have hk : 0 < K := by
    have := sub_pos.mpr ht'
    have : 0 < θ := by linarith
    unfold K
    positivity
  have hS : r < t*(1+K) := by nlinarith
  obtain ⟨u,rfl,rfl,_⟩ := Window.existence (hr.trans_lt hw) hθ.le
  refine ⟨_,hS,u.body Node.root,u.compact_body Node.root,fun _ hz => u.irrational hz,
    ((ENNReal.ofReal_lt_ofReal_iff (hd.trans hD)).mpr hD).trans_eq u.dimension.symm,?_⟩
  intro s hs z hz
  rw [((product_criterion r hr).1 s (hS.trans hs).le).1]
  exact Or.inr ⟨t,K,ht,hk,hs,scales_blocks ht₀ ht' (u.scales hz)⟩

theorem direct_limit_finite (hr : 2 ≤ r) :
    Tendsto (fun s : ℝ => dimH ((Exact r * Exact s)ᶜ)) atTop (𝓝 (ENNReal.ofReal (2/r))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨d,_,had,hd⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
    have hp := ENNReal.ofReal_pos.mp (bot_le.trans_lt had)
    obtain ⟨S,_,F,_,_,hF,hs⟩ := compact_tail r hr d hp
      ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num : (0:ℝ) < 2) (by linarith : 0 < r))).mp hd)
    filter_upwards [eventually_gt_atTop S] with s h
    exact (had.trans hF).trans_le (dimH_mono (hs s h))
  · intro a ha
    filter_upwards [eventually_ge_atTop r] with s hs
    exact (strict_bound hr hs).trans ha

theorem direct_sharp_family : SharpFamily := by
  intro r hr
  exact ⟨all_from hr,finite_from hr,fun _ hs => strict_bound hr hs,direct_limit_finite hr⟩

end Sumsets.MulGrid
