module

public import SpectrumRationalQuestion
public import SpectrumSeries
public import SpectrumPairLower

/-! Correctness and termination of the rational certificate, including both zero endpoints. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b : ℚ}

theorem cast_history (W x y a b : ℚ) (n : ℕ) :
    (ratHistory W x y a b n:ℝ) = history W x y a b n := by
  induction n with
  | zero => simp [ratHistory,history]
  | succ n ih =>
    rw [ratHistory,history]
    push_cast
    rw [ih]

theorem cast_prefix (W x y a b : ℚ) (n : ℕ) :
    (ratPrefix W x y a b n:ℝ) = partialCost W x y a b n := by
  induction n with
  | zero => simp [ratPrefix,partialCost]
  | succ n ih =>
    rw [ratPrefix,add_step]
    push_cast
    rw [ih,cast_history]

theorem cast_visit (h : Allowed W x y a b) {n : ℕ} (hn : ready W x y a b n) :
    (ratVisit W x y a b n:ℝ) = visitCost W x y a b := by
  unfold ratVisit
  by_cases hb : b = 0
  · rw [ite_eq_left hb,h.at_zero (by exact_mod_cast hb)]
    unfold ratCost cost
    push_cast
    rfl
  have he : (a:ℝ)*history W x y a b n ≤ b := by
    rw [← cast_history]
    exact_mod_cast (show a*ratHistory W x y a b n ≤ b from hn.resolve_left hb)
  rw [ite_eq_right hb,h.initial he,finalCost,ratCost,cost]
  push_cast
  rw [cast_prefix,cast_history]

theorem cast_answer (h : Allowed W x y a b) {n : ℕ} (hn : ready W x y a b n) :
    (ratAnswer W x y a b n:ℝ) = answer W x y a b := by
  have hp : 0 < a := by exact_mod_cast h.ap
  rw [ratAnswer,ite_eq_right hp.ne',answer]
  unfold ratValue ratCost value cost inverse
  push_cast
  rw [cast_visit h hn]

theorem ready_at (h : Allowed W x y a b) : ∃ n, ready W x y a b n := by
  by_cases hb : b = 0
  · exact ⟨0,Or.inl hb⟩
  obtain ⟨n,hn,_⟩ := h.eventually_fixed (lt_of_le_of_ne h.bp
    (by exact_mod_cast Ne.symm hb))
  rw [← cast_history] at hn
  exact ⟨n,Or.inr (by exact_mod_cast hn)⟩

theorem zero_pair {W x y : ℝ} (hx : 1 ≤ x) (hy : x < y) (hw : y < W) :
    size (two W x y 0 0) (2/(1+W)) := by
  have h : two W x y 0 0 = levels W {x,y} (fun _ => 0) := by
    ext z
    simp [two,levels]
  rw [h]
  apply zero_size (hx.trans_lt (hy.trans hw))
  intro r hr
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · exact hx
  exact hx.trans hy.le

theorem evaluation : Evaluation := by
  intro W x y a b hx hy hw he
  have h₁ : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have h₂ : (x:ℝ) < y := by exact_mod_cast hy
  have h₃ : (y:ℝ) < W := by exact_mod_cast hw
  obtain ⟨ha,hc,hb,hd,hs⟩ := (pair_test _ _ _ _ _ h₁ h₂ h₃).mp he
  rcases eq_or_lt_of_le ha with h|h
  · have hz : a = 0 := by exact_mod_cast h.symm
    have hz' : b = 0 := by
      have hp := sub_pos.mpr h₃
      rw [← h,zero_div,div_le_iff₀ hp,zero_mul] at hs
      exact_mod_cast le_antisymm hs hb
    subst a b
    refine ⟨⟨0,Or.inl rfl⟩,?_⟩
    intro n _
    obtain ⟨hp,he',_⟩ := zero_pair h₁ h₂ h₃
    simp only [ratAnswer,ite_true,Rat.cast_zero]
    push_cast
    exact ⟨by exact_mod_cast hp,he'⟩
  have hA : Allowed W x y a b := ⟨h₁,h₂,h₃,h,hc,hb,hd,hs⟩
  refine ⟨ready_at hA,?_⟩
  intro n hn
  have hp := hA.positive
  rw [← cast_answer hA hn] at hp
  exact ⟨by exact_mod_cast hp,by rw [cast_answer hA hn];exact hA.pair⟩

theorem pair_rational : PairRational := by
  intro W x y a b hx hy hw he
  obtain ⟨⟨n,hn⟩,hc⟩ := evaluation W x y a b hx hy hw he
  exact ⟨_,hc n hn⟩

end Sumsets.Spectra.Duo
