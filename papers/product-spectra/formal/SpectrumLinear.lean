module

public import SpectrumZero
public import ProductProfiles

/-! One prescribed value and any number of linearly aligned values. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.MulGrid

variable {W x y a b t z : ℝ} {A B : Set ℝ}

theorem at_order (hx : 1 ≤ x) (hw : x < W) (ht : 0 < t) (ht' : t ≤ 1/W)
    (hz : z ∈ Exact (1+W)) :
    z ∈ LastPair (1+x) (1+W) (1/t) ↔ f z x = t*(W-x) := by
  have h₀ : 0 < W := by linarith
  have h₁ : 2 ≤ 1+x := by linarith
  have h₂ : 1+x < 1+W := by linarith
  have h₃ : 1+W-1 ≤ 1/t := by
    rw [add_sub_cancel_left,le_div_iff₀ ht,mul_comm]
    exact (le_div_iff₀ h₀).mp ht'
  have he := last_gt h₁ h₂ h₃
  have hr := last_value (irr (hx.trans_lt hw) hz) h₁ he.le
  have hs : (1+x)^2/(lastOrder (1+x) (1+W) (1/t)-(1+x)) = t*(W-x) := by
    have : 0 < 1+x := by linarith
    have : 0 < W-x := by linarith
    rw [lastOrder,add_sub_cancel_left,add_sub_add_left_eq_sub]
    field_simp
  simp only [LastPair,mem_ofPred,hz,true_and,rate_iff h₁ h₂,hr,he,hs,f]

theorem linear_formula {W t : ℝ} (hW : 1 < W) (ht : 0 < t) (ht' : t ≤ 1/W) :
    D (1+W) (1/t) = (2-t*(W-1)/(1-t))/(1+W) := by
  have he : t < 1 := ht'.trans_lt ((div_lt_one (by linarith : 0 < W)).mpr hW)
  have h₀ : 1 < 1/t := (one_lt_div ht).mpr he
  unfold D
  congr 1
  field_simp
  ring

theorem common_slope : CommonSlope := by
  intro W t hW ht ht' S hS hn
  rcases ht.eq_or_lt with rfl|ht
  · simpa using zero_size hW (S := S) (fun _ h => (hS h).1)
  obtain ⟨x,hx⟩ := hn.resolve_right ht.ne'
  have h₀ : 0 < W := by linarith
  have h₁ : 1+W-1 ≤ 1/t := by
    rw [add_sub_cancel_left,le_div_iff₀ ht,mul_comm]
    exact (le_div_iff₀ h₀).mp ht'
  have hw : 2 < 1+W := by linarith
  have hs : Profile (1+W) (1/t) ⊆ levels W S (fun u => t*(W-u)) := by
    intro z hz
    refine ⟨hz.1,fun u hu => ?_⟩
    obtain ⟨hl,hr⟩ := hS hu
    exact (at_order hl hr ht ht' hz.1).mp (law_last (by linarith) hz)
  have hv : levels W S (fun u => t*(W-u)) ⊆ LastPair (1+x) (1+W) (1/t) := by
    intro z hz
    exact (at_order (hS hx).1 (hS hx).2 ht ht' hz.1).mpr (hz.2 x hx)
  rw [← linear_formula hW ht ht']
  have ha : size (Profile (1+W) (1/t)) (D (1+W) (1/t)) :=
    ⟨D_pos hw h₁, (complete_profiles _ _ hw h₁).1⟩
  exact ha.between hs hv (last_upper (by linarith [(hS hx).1]) (by linarith [(hS hx).2]) h₁)

theorem value_eq (hx : 1 ≤ x) (hw : x < W) (ha : a ≤ (W-x)/W) :
    value x a W = (2-a/(W-x)*(W-1)/(1-a/(W-x)))/(1+W) := by
  have hp := sub_pos.mpr hw
  have he : a < W-x := ha.trans_lt (div_lt_self hp (hx.trans_lt hw))
  have ht : a/(W-x) < 1 := (div_lt_one hp).mpr he
  have hd : 0 < W-x-a := by linarith
  have hd' : 0 < 1-a/(W-x) := by linarith
  unfold value cost
  congr 2
  field_simp

theorem one_size (hx : 1 ≤ x) (hw : x < W) (ha : 0 ≤ a) (ha' : a ≤ (W-x)/W) :
    size (one W x a) (value x a W) := by
  have hp := sub_pos.mpr hw
  have hW : 0 < W := by linarith
  have ht : a/(W-x) ≤ 1/W := by
    rw [div_le_div_iff₀ hp hW,one_mul]
    exact (le_div_iff₀ hW).mp ha'
  have h := common_slope W _ (hx.trans_lt hw) (div_nonneg ha hp.le) ht {x}
    (singleton_subset_iff.mpr ⟨hx,hw⟩) (Or.inl (singleton_nonempty x))
  rw [value_eq hx hw ha']
  have he : levels W {x} (fun u => a/(W-x)*(W-u)) = one W x a := by
    ext z
    simp [levels,one,div_mul_cancel₀ _ hp.ne']
  rwa [he] at h

theorem one_value : OneValue := by
  intro W x a hx hw
  refine ⟨⟨?_,fun h => (one_size hx hw h.1 h.2).nonempty⟩,one_size hx hw⟩
  rintro ⟨z,hz,rfl⟩
  have h := uniform_cap (show 2 ≤ 1+x by linarith) (show 1+x < 1+W by linarith) hz
  rw [add_sub_add_left_eq_sub,add_sub_cancel_left] at h
  exact ⟨(uniform_lub (irr (hx.trans_lt hw) hz) (by linarith : 2 ≤ 1+x)).2.1,h⟩

theorem rational_one : RationalOne := by
  intro W x a hx hw he
  have h₁ : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have h₂ : (x:ℝ) < W := by exact_mod_cast hw
  obtain ⟨hl,hu⟩ := (one_value _ _ _ h₁ h₂).1.mp he
  obtain ⟨hp,hd,_⟩ := one_size h₁ h₂ hl hu
  let d := (2-a*(W-1)/(W-x-a))/(1+W)
  have hh : (d:ℝ) = value x a W := by
    unfold d value cost
    push_cast
    rfl
  refine ⟨d,?_,hd.trans (congrArg ENNReal.ofReal hh.symm)⟩
  rw [← hh] at hp
  exact_mod_cast hp

end Sumsets.Spectra
