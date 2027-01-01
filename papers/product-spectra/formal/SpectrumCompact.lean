module

public import SpectrumSamples

/-! Take all coordinate limits along the same ultrafilter. No count of arguments enters this step. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

namespace Centre
def along : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance : along.NeBot := by unfold along; infer_instance

theorem late : along ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

theorem compact {f : ℕ → ℝ} {a b : ℝ} (hf : ∀ᶠ n in along, f n ∈ Icc a b) :
    Tendsto f along (𝓝 (limUnder along f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a:=a) (b:=b)).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map f) (by rw [Ultrafilter.coe_map,le_principal_iff]; exact hf)
  have hh : Tendsto f along (𝓝 x) := by rw [Ultrafilter.coe_map] at hx; exact hx
  rw [hh.limUnder_eq]
  exact hh

@[expose] def tol (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem tp (n : ℕ) : 0 < tol n := by unfold tol; positivity
theorem vanishes : Tendsto tol along (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mono_left late
theorem plus (a : ℝ) : Tendsto (fun n => a+tol n) along (𝓝 a) := by
  simpa only [add_zero] using vanishes.const_add a
theorem minus (a : ℝ) : Tendsto (fun n => a-tol n) along (𝓝 a) := by
  simpa only [sub_zero] using vanishes.const_sub a
theorem inside (k : ℤ) : ∀ᶠ n : ℕ in along, -(n:ℤ) ≤ k := by
  filter_upwards [(eventually_ge_atTop (-k).toNat).filter_mono late] with n hn
  omega

variable (A : ∀ n, Sample D d j (tol n) n)

def T (k : ℤ) := limUnder along fun n => (A n).T k
def L (k : ℤ) := limUnder along fun n => (A n).L k
def S (k : ℤ) := limUnder along fun n => (A n).S k
def U (i : ℝ) (k : ℤ) := limUnder along fun n => (A n).U i k

theorem jump (k : ℤ) : Tendsto (fun n => (A n).T k) along (𝓝 (T A k)) := by
  apply compact (a:=1) (b:=D.W+1)
  filter_upwards [inside k,vanishes.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  exact ⟨((A n).range k hn).1,((A n).range k hn).2.2.trans (by linarith only [he])⟩

theorem total (k : ℤ) : Tendsto (fun n => (A n).L k) along (𝓝 (L A k)) := by
  apply compact (a:=1) (b:=(D.W+1)/(D.a D.x/2))
  filter_upwards [inside k,vanishes.eventually (gt_mem_nhds zero_lt_one),
    vanishes.eventually (gt_mem_nhds (half_pos D.ap))] with n hn he ha
  obtain ⟨hl,h₁,h₂⟩ := (A n).range k hn
  refine ⟨hl.trans h₁,(le_div_iff₀ (half_pos D.ap)).mpr ?_⟩
  linarith only [h₂,(A n).main k hn,D.start,he,
    mul_le_mul_of_nonneg_right ha.le (zero_le_one.trans (hl.trans h₁))]

theorem cost (k : ℤ) : Tendsto (fun n => (A n).S k) along (𝓝 (S A k)) :=
  compact ((inside k).mono fun n hn => ((A n).cost k hn).1)

theorem height (hi : i ∈ D.I) (k : ℤ) :
    Tendsto (fun n => (A n).U i k) along (𝓝 (U A i k)) := by
  apply compact (a:=D.a i-1) (b:=1)
  filter_upwards [inside k,vanishes.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  obtain ⟨hl,hr⟩ := ((A n).scores i hi k hn).1
  exact ⟨by linarith only [hl,he],hr⟩

end Centre
end Sumsets.Spectra.Many
