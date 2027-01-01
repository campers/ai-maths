module

public import DoublingQuestion
public import NicolasDouble
import Mathlib.Tactic.Linarith

/-! Proof of the standalone questions with the two arithmetic costs and actual groups. -/

@[expose] public noncomputable section
namespace Nicolas
open MaxOrder.Packing MaxOrder.Doubles Real MeasureTheory

theorem largest_iff {cost : ℕ → ℕ} {i : Bool}
    (hc : ∀ k : ℕ, expense i k = (cost k : ℝ)) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    Largest cost ρ m ↔ m = champion i ρ := by
  constructor
  · rintro ⟨hm,h⟩
    obtain ⟨hle,he⟩ := h (champion i ρ) (champion_pos ..)
    have hb := champion_best hρ i hm
    rw [hc,hc] at hb
    refine le_antisymm (champion_largest hρ i hm ?_) (he (by linarith))
    rw [hc,hc]
    linarith
  rintro rfl
  refine ⟨champion_pos .., fun k hk => ?_⟩
  have hb := champion_best hρ i hk
  rw [hc,hc] at hb
  refine ⟨by linarith,fun he => champion_largest hρ i hk ?_⟩
  rw [hc,hc]
  linarith

theorem price_iff (z : ℝ) :
    z ∈ prices ↔ champion true (exp z) = 2 * champion false (exp z) := by
  change (∃ m : ℕ, Largest cycle (exp z) m ∧ Largest matrix (exp z) (2*m)) ↔ _
  simp only [largest_iff (cost := cycle) cycleCost_eq (exp_pos z),
    largest_iff (cost := matrix) weight_cost (exp_pos z)]
  simp [eq_comm]

theorem increasing (i : Bool) : Monotone fun z : ℝ => champion i (exp z) := by
  intro a b h
  exact Nat.le_of_dvd (champion_pos ..)
    (Finset.prod_dvd_prod_of_subset _ _ Prod.fst (selection_mono i (exp_le_exp.mpr h)))

theorem measurable_prices : MeasurableSet prices := by
  have he : prices = {z : ℝ | champion true (exp z) = 2 * champion false (exp z)} :=
    Set.ext price_iff
  rw [he]
  exact measurableSet_eq_fun (increasing true).measurable
    (measurable_const.mul (increasing false).measurable)

/-- Theorem 1, including both the quantified lower bound and the range statement. -/
theorem answer_doubling : Attained ∧ Doubling ∧ Intersection := by
  refine ⟨fun n hn => ⟨(g_max n).1,(G_max hn).1⟩,⟨measurable_prices,?_,?_⟩,
    double_intersection⟩
  · filter_upwards [abundant] with T ht
    have he : Set.Ico 0 T ∩ prices =
        {z ∈ Set.Ico 0 T | champion true (exp z) = 2 * champion false (exp z)} := by
      ext z
      exact and_congr_right fun _ => price_iff z
    rwa [he]
  intro R
  obtain ⟨ρ,hρ,he⟩ := unbounded_double (max R 0)
  obtain ⟨hr,hp⟩ := max_lt_iff.mp hρ
  exact ⟨ρ,hp,hr,champion false ρ,
    (largest_iff (cost := cycle) cycleCost_eq hp _).mpr rfl,
    (largest_iff (cost := matrix) weight_cost hp _).mpr he.symm⟩

end Nicolas
