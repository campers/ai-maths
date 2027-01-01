module

public import PriceSwitch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Doubles
open Finset Real Packing

/-- The largest optimizer of B log m minus its arithmetic cost. -/
def champion (i : Bool) (B : ℝ) := encoded (selection i B)

theorem champion_pos (i : Bool) (B : ℝ) : 0 < champion i B :=
  encoded_pos (selection_valid i B)

def advance (u : Lot) : Lot := (u.1,if u.1 = 2 then u.2+1 else u.2)

theorem advance_inj : Function.Injective advance := by
  rintro ⟨p,k⟩ ⟨q,j⟩ h
  have he : p = q := congrArg Prod.fst h
  subst q
  by_cases h2 : p = 2 <;> simp [advance,h2] at h ⊢ <;> exact h

theorem shifted (k : ℕ) : rate true (2,k+1) = rate false (2,k) := by
  rcases k with _|k
  · norm_num [rate,fee,charge,gain]
  rw [rate,rate,fee_high Nat.prime_two true (by omega) (by omega),
    fee_high Nat.prime_two false (by omega) (by simp)]
  simp only [gain,mult,ite_true,Bool.false_eq_true,ite_false,pow_one]
  rw [pow_succ]
  ring

theorem advance_mem {B : ℝ} {u : Lot} (hu : u ∈ selection false B) :
    advance u ∈ selection true B := by
  rcases u with ⟨p,k⟩
  obtain ⟨h,h'⟩ := mem_selection.mp hu
  refine mem_selection.mpr ⟨h,?_⟩
  by_cases he : p = 2
  · subst p
    simpa only [advance,ite_true,shifted] using h'
  simp only [advance,ite_eq_right he]
  rw [rate_iff h]
  have hs := saved_nonneg h
  rw [saved] at hs
  linarith [(rate_iff h).mp h']

theorem outside_selection {T z : ℝ} (hz : z ∈ Set.Ico 0 T)
    (h : z ∉ cover T (pool T)) :
    selection true (exp z) = insert (2,0)
      ((selection false (exp z)).image advance) := by
  ext ⟨p,k⟩
  rw [mem_insert,mem_image]
  constructor
  · intro hu
    by_cases he : p = 2
    · subst p
      cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        rw [mem_selection,shifted] at hu
        exact Or.inr ⟨(2,k),mem_selection.mpr ⟨Nat.prime_two,hu.2⟩,by simp [advance]⟩
    exact Or.inr ⟨(p,k),outside_odd hz h he hu,by simp [advance,he]⟩
  rintro (hp|⟨u,hu,he⟩)
  · rw [hp,mem_selection]
    refine ⟨Nat.prime_two,?_⟩
    norm_num [rate,fee,charge]
    positivity
  rw [← he]
  exact advance_mem hu

theorem outside_double {T z : ℝ} (hz : z ∈ Set.Ico 0 T)
    (h : z ∉ cover T (pool T)) :
    champion true (exp z) = 2 * champion false (exp z) := by
  have hh : (2,0) ∉ (selection false (exp z)).image advance := by
    intro hu
    obtain ⟨⟨p,k⟩,_,he⟩ := mem_image.mp hu
    have ht : p = 2 := congrArg Prod.fst he
    subst p
    simp [advance] at he
  rw [champion,champion,encoded,outside_selection hz h,prod_insert hh,
    prod_image advance_inj.injOn]
  rfl

open MeasureTheory Filter

/-- For all large T, a set of length at least T/250 gives exact doubling. -/
theorem abundant : ∀ᶠ T : ℝ in atTop,
    T/250 ≤ volume.real {z ∈ Set.Ico 0 T | champion true (exp z) = 2*champion false (exp z)} := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    eventually_ge_atTop (1000*(reserveSum 12000+4*width 3))] with T ht hl
  let S := {z ∈ Set.Ico 0 T | champion true (exp z) = 2*champion false (exp z)}
  have hs : S ⊆ Set.Ico 0 T := fun _ h => h.1
  have h : Set.Ico 0 T ⊆ cover T (pool T) ∪ S := by
    intro z hz
    by_cases hh : z ∈ cover T (pool T)
    · exact Or.inl hh
    exact Or.inr ⟨hz,outside_double hz hh⟩
  have hf : volume (cover T (pool T) ∪ S) < ⊤ :=
    measure_union_lt_top (cover_finite ..) (measure_lt_top_of_subset hs measure_Ico_lt_top.ne)
  have hm := (measureReal_mono h hf.ne).trans (measureReal_union_le _ _)
  rw [Real.volume_real_Ico,sub_zero,max_eq_left (by linarith)] at hm
  change T/250 ≤ volume.real S
  linarith [cover_bound (by linarith) (pool_ok ht)]

theorem unbounded_double (R : ℝ) : ∃ B : ℝ, R < B ∧ champion true B = 2*champion false B := by
  obtain ⟨T,hT,h⟩ := (abundant.and (eventually_gt_atTop (250*max R 0))).exists
  by_contra! he
  have hs : {z ∈ Set.Ico 0 T | champion true (exp z) = 2*champion false (exp z)}
      ⊆ Set.Ico 0 R := by
    intro z hz
    have ht : exp z ≤ R := le_of_not_gt (fun h => he _ h hz.2)
    exact ⟨hz.1.1,by linarith [add_one_le_exp z]⟩
  have hm := hT.trans (measureReal_mono hs measure_Ico_lt_top.ne)
  rw [Real.volume_real_Ico,sub_zero] at hm
  linarith

end MaxOrder.Doubles
