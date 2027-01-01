module

public import ProductBoundary

/-! There are targets with this exact transition for every lower order at once. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory Pointwise
open Sumsets.Back

variable {r s d z a b : ℝ} {A B : Set ℝ} {w θ u v : ℝ}

theorem law_from_windows {C : ℝ} (hw : 2 < w) (hθ : w-1 ≤ θ)
    (hc : 1 ≤ C) (hx : z ∈ Exact w) (hs : Scales z w θ C) (hp : z ∈ passAll w θ) :
    z ∈ Profile w θ := by
  have ht : 1 ≤ θ := by linarith
  have h := matching {z} w θ C hw ht hc (fun _ he => (mem_singleton_iff.mp he).symm ▸ hs)
  refine ⟨hx,?_⟩
  intro r hr
  constructor
  · intro s hrs
    refine ⟨fun he => ?_,hp r s hr hrs⟩
    by_contra! hg
    have hrw : r < w := (rate_data hr hw.le hrs (hθ.trans_lt hg)).1
    have hm : r*(w-r+θ*r) < (w-r)*s := by
      have h₀ : 0 < r := by linarith
      rw [Rate,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hg
      linarith only [hg]
    have ho : z ∈ Obstruction r s := by
      rw [← ((membership r hr).1 s hrs).2]
      exact (h r hr hrw).1 s hm (mem_singleton z)
    exact (((product_criterion r hr).1 s hrs).1.symm.subset (Or.inr ho)) he
  refine ⟨fun he => ?_,fun hh =>
    contains_lower hr (Or.inl ⟨r,le_rfl,rfl⟩) (Or.inr rfl) hw.le hh hx⟩
  by_contra! hrw
  have ho : z ∈ ObstructionInf r := by
    rw [← (membership r hr).2.2]
    exact (h r hr hrw).2 (mem_singleton z)
  exact ((worst_compl hr).symm.subset ho) he

theorem law_large (hw : 2 < w) (hθ : w-1 ≤ θ) :
    LargeAt (D w θ) (Profile w θ) := by
  obtain ⟨t,rfl,rfl,_⟩ := Window.existence hw hθ
  apply large_drop (window_large t)
  apply measure_mono_null _ (simultaneous_null hw hθ)
  rintro z ⟨⟨hz,hx⟩,hh⟩
  exact ⟨hx,fun hp => hh (law_from_windows hw hθ t.constraint hx (t.scales hz) hp)⟩

theorem law_last (hr : 2 ≤ r) : Profile w θ ⊆ LastPair r w θ :=
  fun _ hx => ⟨hx.1,(hx.2 r hr).1⟩

theorem last_upper (hr : 2 ≤ r) (hw : r < w) (hθ : w-1 ≤ θ) :
    dimH (LastPair r w θ) ≤ ENNReal.ofReal (D w θ) := by
  have hp : θ-1 ≠ 0 := by linarith
  have hc : ContinuousAt (fun u : ℝ => D w u) θ := by
    unfold D
    exact ((continuousAt_const.mul continuousAt_id |>.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hp).div_const w
  have hu : Tendsto (fun u : ℝ => D w u) (𝓝[>] θ) (𝓝 (D w θ)) :=
    hc.continuousWithinAt.tendsto
  apply ge_of_tendsto (ENNReal.tendsto_ofReal hu)
  filter_upwards [eventually_mem_nhdsWithin] with u h
  change θ < u at h
  have hs := (last_gt hr hw (hθ.trans h.le)).le
  have hm := last_rate (θ := u) hr hw
  have hh := (level_finite hr (hr.trans hw.le) hs (hθ.trans_lt (h.trans_eq hm.symm))).2.1
  rw [hm] at hh
  apply le_trans _ hh.le
  apply dimH_mono
  rintro z ⟨hz,hg⟩
  exact ⟨hz,fun he => h.not_ge (hm.symm.trans_le ((hg _ hs).mp he))⟩

theorem complete_profiles : CompleteProfiles := by
  intro w θ hw hθ
  have hp := (D_pos hw hθ).le
  have hh := law_large hw hθ
  refine ⟨⟨le_antisymm ((dimH_mono (law_last le_rfl)).trans (last_upper le_rfl hw hθ))
    (large_dim hp hh),hh⟩,?_⟩
  intro r hr hrw
  have hl := large_mono hh (law_last hr)
  exact ⟨le_antisymm (last_upper hr hrw hθ) (large_dim hp hl),hl⟩

end Sumsets.MulGrid
