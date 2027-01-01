module

public import SpectrumDescent

/-! Normalise the cost of the first n backward steps at the visit. The incoming cost has coefficient c_n. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

@[expose] def finalCost (W x y a b s : ℝ) (n : ℕ) :=
  partialCost W x y a b n+(s-a)*history W x y a b n

theorem begin_cost : finalCost W x y a b s 0 = s := by
  simp [finalCost,history,partialCost]

theorem add_step (j : ℕ) : partialCost W x y a b (j+1) =
    partialCost W x y a b j+(x-1+a)*history W x y a b (j+1) := by
  rw [partialCost,partialCost,Finset.sum_range_succ]
  ring

namespace Allowed
variable (h : Allowed W x y a b)
local notation "T₀" => down W x y a b
local notation "t₀" => turn x y a b
local notation "c₀" => history W x y a b
local notation "P₀" => partialCost W x y a b
local notation "G₀" => visitCost W x y a b
local notation "τ₀" => inverse x a (visitCost W x y a b)
local notation "K₀" => finalCost W x y a b
include h

theorem fixed_order (hu : t₀ ≤ u) (hv : u ≤ v) (hs : 0 ≤ s+x-1) :
    move x a v s ≤ move x a u s := by
  rw [move,move,div_le_div_iff₀ (h.len_pos (hu.trans hv)) (h.len_pos hu),length,length,
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right h.ap]
  linarith only [mul_nonneg hs (sub_nonneg.mpr hv)]

theorem change (s : ℝ) (j : ℕ) :
    K₀ s (j+1) = K₀ (move x a (T₀ j) s) j := by
  rw [finalCost,add_step,finalCost,move,← h.step_len j]
  have hD := h.len_pos (h.step_range j).1
  have hb := h.balance j
  rw [← h.step_len j] at hb
  field_simp
  linarith only [hb]

theorem cost_inc (j : ℕ) {s u : ℝ} (hs : s ≤ u) : K₀ s j ≤ K₀ u j :=
  add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hs _) (h.hist_pos j).le) _

theorem past_low : Monotone (K₀ (cost x a W)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [h.change]
  apply h.cost_inc
  have hs := h.ap.trans (h.lower h.turn_le)
  have he := h.fixed_order (s:=cost x a W) (h.step_range n).1 (h.step_range n).2
    (by linarith only [hs,h.base])
  rwa [h.fixed h.turn_le] at he

theorem past_high : Antitone (K₀ (cost x a t₀)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [h.change]
  apply h.cost_inc
  have hs := h.ap.trans (h.lower le_rfl)
  have he := h.fixed_order (s:=cost x a t₀) le_rfl (h.step_range n).1
    (by linarith only [hs,h.base])
  rwa [h.fixed le_rfl] at he

theorem partial_upper (n : ℕ) : P₀ n ≤ cost x a t₀ := by
  have hh := h.past_high (Nat.zero_le n)
  rw [begin_cost] at hh
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (h.lower le_rfl).le) (h.hist_pos n).le)) hh

theorem converges : Tendsto P₀ atTop (𝓝 G₀) := by
  have hm : Monotone P₀ := by
    apply monotone_nat_of_le_succ
    intro n
    rw [add_step]
    exact le_add_of_nonneg_right (mul_pos h.coeff (h.hist_pos _)).le
  exact tendsto_atTop_ciSup hm ⟨cost x a t₀,by
    rintro _ ⟨n,rfl⟩
    exact h.partial_upper n⟩

theorem final_limit (s : ℝ) : Tendsto (K₀ s) atTop (𝓝 G₀) := by
  unfold finalCost
  simpa only [mul_zero,add_zero] using h.converges.add (h.vanishes.const_mul (s-a))

theorem start_bound (n : ℕ) : K₀ (cost x a W) n ≤ G₀ :=
  ge_of_tendsto (h.final_limit _) ((eventually_ge_atTop n).mono fun _ hi => h.past_low hi)

theorem g_lower : cost x a W ≤ G₀ := by simpa only [begin_cost] using h.start_bound 0
theorem g_upper : G₀ ≤ cost x a t₀ :=
  le_of_tendsto h.converges (Eventually.of_forall h.partial_upper)
theorem g_pos : a < G₀ := (h.lower h.turn_le).trans_le h.g_lower
theorem tau_ge : t₀ ≤ τ₀ := (h.position h.g_pos le_rfl).2.mpr h.g_upper
theorem tau_le : τ₀ ≤ W := (h.position h.g_pos h.turn_le).1.mpr h.g_lower
theorem tau_eq : cost x a τ₀ = G₀ := h.inversion h.g_pos h.g_upper

theorem positive : 0 < answer W x y a b :=
  lt_min (h.value_pos h.turn_le) (h.value_pos h.tau_ge)

end Allowed
end Sumsets.Spectra.Duo
