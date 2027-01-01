module

public import SpectrumPassage
public import SpectrumPairUpper

/-! Each smaller exponent is realised locally. Taking the supremum proves (10). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

open Relation
namespace Room
variable (h : Room W x y a b d u) {p q : State}
local notation "t₀" => turn x y a b
local notation "G₀" => visitCost W x y a b
local notation "τ₀" => inverse x a (visitCost W x y a b)
local notation "c₀" => history W x y a b
local notation "K₀" => finalCost W x y a b
local notation "T₀" => down W x y a b
local notation "E₀" => Edge W x y a b d
include h

theorem produces {v w : ℝ} (hv : v < w) :
    LargeAt d (two W x y a b ∩ Ioo v w) := by
  obtain ⟨F,h₁,hg,hw,hb⟩ := h.itinerary
  let T (n : ℕ) := (F (n+1)).J
  let L (n : ℕ) := length x a (T n)
  let S (n : ℕ) := (F n).S
  have ht n : T n ∈ Icc t₀ W := (h₁ n).1
  have hr : RangeBounds T L t₀ (length x a W) := by
    refine ⟨h.ok.turn_one,fun n => ⟨(ht n).1,h.ok.duration (ht n).1,?_⟩⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_right (ht n).2 _) h.ok.ap.le
  have hs : Costs T L S := by
    refine ⟨(hg 0).1,?_⟩
    intro n
    have he : S (n+1) = move x a (T n) (S n) := congrArg State.S (h₁ n).2.2
    rw [he]
    exact div_mul_cancel₀ _ (hr.pos n).ne'
  have hV : Scores T L (fun n => (F n).V) y := by
    refine ⟨⟨h.ok.bp.trans (hg 0).2.1,(hg 0).2.2⟩,?_⟩
    intro n
    have he : (F (n+1)).V = max (F n).V (T n-y)/L n := congrArg State.V (h₁ n).2.2
    dsimp only
    rw [he,div_mul_cancel₀ _ (hr.pos n).ne']
  have hA : Scores T L (fun _ => a) x := by
    refine ⟨⟨h.ok.ap.le,h.ok.small.le⟩,?_⟩
    intro n
    rw [max_eq_right (by linarith only [h.ok.turn_gt,(ht n).1] : a ≤ T n-x)]
    exact mul_div_cancel₀ _ h.ok.ap.ne'
  have hC : Low (fun _ : ℕ => a) a := ⟨fun _ hh => Eventually.of_forall fun _ => hh.le,
    fun _ hh => (Eventually.of_forall fun _ => hh).frequently⟩
  have hp : Prescribe W {x,y} (data x a b) T L := by
    refine ⟨h.ok.ww,hw,?_⟩
    intro r he
    simp only [mem_insert_iff,mem_singleton_iff] at he
    rcases he with rfl|rfl
    · exact ⟨h.ok.base,_,hA,by simpa [data] using hC⟩
    exact ⟨h.ok.wy.le,_,hV,by simpa [data,h.ok.xy.ne'] using hb⟩
  rw [h.ok.pair_eq]
  apply local_large hr hs hp h.pos _ hv
  apply Eventually.of_forall
  intro n
  rw [rate,le_div_iff₀ (by linarith only [hr.low n])]
  exact le_sub_iff_add_le'.mpr (h₁ n).2.1

end Room

namespace Allowed
variable (h : Allowed W x y a b)
include h

theorem local_pair {v w : ℝ} (hv : v < w) :
    dimH (two W x y a b ∩ Ioo v w) = ENNReal.ofReal (answer W x y a b) := by
  refine le_antisymm ((dimH_mono inter_subset_left).trans h.upper_dim) (dim_of_smaller ?_)
  intro d hd he
  exact (show Room W x y a b d (answer W x y a b-d) from
    ⟨h,hd,sub_pos.mpr he,by linarith only [he]⟩).produces hv

theorem pair : dimH (two W x y a b) = ENNReal.ofReal (answer W x y a b) :=
  le_antisymm h.upper_dim ((h.local_pair zero_lt_one).symm.trans_le (dimH_mono inter_subset_left))

end Allowed

theorem pair_formula : PairFormula := fun _ _ _ _ _ h => ⟨h.positive,h.pair⟩

end Sumsets.Spectra.Duo
