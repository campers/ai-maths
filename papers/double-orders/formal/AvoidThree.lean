module

public import SwitchLength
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

open MeasureTheory

def forbidden (p : ℕ) (T : ℝ) := (Set.Ico 0 T ∩ periodic p) ∪ first p
def reduced (p : ℕ) (T : ℝ) := ((Set.Ico 0 T ∩ periodic p) \ periodic 3) ∪ first p

theorem forbidden_finite (p : ℕ) (T : ℝ) : volume (forbidden p T) < ⊤ :=
  measure_union_lt_top (measure_lt_top_of_subset Set.inter_subset_left measure_Ico_lt_top.ne)
    measure_Ico_lt_top

theorem reduced_subset (p : ℕ) (T : ℝ) : reduced p T ⊆ forbidden p T :=
  Set.union_subset_union_left _ Set.sdiff_subset

theorem reduced_finite (p : ℕ) (T : ℝ) : volume (reduced p T) < ⊤ :=
  measure_lt_top_of_subset (reduced_subset p T) (forbidden_finite p T).ne

theorem forbidden_length {p : ℕ} (hp : p.Prime) {T : ℝ} (hT : 0 ≤ T) :
    volume.real (forbidden p T) ≤ T * mass p + 4*width p := by
  have h := period_length hp hT
  refine (measureReal_union_le _ _).trans ?_
  rw [first_length hp]
  linarith

theorem crude {p : ℕ} (hp : p.Prime) {T : ℝ} (hT : 0 ≤ T) (hu : log p ≤ 4*T) :
    volume.real (reduced p T) ≤ 17*T*mass p := by
  apply (measureReal_mono (reduced_subset p T) (forbidden_finite p T).ne).trans
  apply (forbidden_length hp hT).trans
  have he : width p = log p * mass p := by
    rw [mass,mul_div_cancel₀ _ (logp hp).ne']
  linarith [mul_le_mul_of_nonneg_right hu (mass_pos hp).le]

theorem overlap {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T →
      volume.real (reduced p T) ≤ (2/3)*T*mass p + C := by
  obtain ⟨m,hm⟩ := three_shifts hp h5
  let a : ℝ := m*log p
  let R := 2*|a|
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨2*R*mass p + 3*width p, by have := mass_pos hp; have := (width_bounds hp).1; positivity,?_⟩
  intro T ht
  let A := (Set.Ico 0 T ∩ periodic p) \ periodic 3
  let D := Set.Ico (-R) (T+R) ∩ periodic p
  have hD : volume D ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left measure_Ico_lt_top.ne
  have ma : MeasurableSet A :=
    (measurableSet_Ico.inter (periodic_meas p)).diff (periodic_meas 3)
  have hin : ∀ (d : ℝ), -R ≤ d → d ≤ R → ∀ j : ℤ, d = j * log p →
      (fun z => z+d) ⁻¹' A ⊆ D := by
    rintro d hl hu j he z ⟨⟨⟨h1,h2⟩,hz⟩,_⟩
    change 0 ≤ z+d at h1
    change z+d < T at h2
    change z+d ∈ periodic p at hz
    have hm' := periodic_move (-j) hz
    rw [Int.cast_neg,neg_mul,← he,add_neg_cancel_right] at hm'
    exact ⟨⟨by linarith,by linarith⟩,hm'⟩
  have h1 : A ⊆ D := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩,hz.1.2⟩
  have h2 := hin a (by unfold R; linarith [neg_le_abs a,abs_nonneg a])
    (by unfold R; linarith [le_abs_self a,abs_nonneg a]) m rfl
  have h3 := hin (a+a) (by unfold R; linarith [neg_le_abs a])
    (by unfold R; linarith [le_abs_self a]) (m+m) (by rw [Int.cast_add,add_mul])
  have he := triple_length (ma.preimage (measurable_add_const a))
    (ma.preimage (measurable_add_const (a+a))) hD h1 h2 h3 (by
      rw [Set.disjoint_left]
      intro z hz hz'
      exact (hm z).elim hz.1.2 (fun h => h.elim hz.2.2 hz'.2))
  rw [shift_length,shift_length] at he
  have h4 : volume.real D ≤ (T+R- -R)*mass p + 3*width p :=
    period_length hp (by linarith)
  have h5' : volume.real (reduced p T) ≤ volume.real A + width p := by
    rw [reduced,← first_length hp]
    exact measureReal_union_le _ _
  linarith [mul_nonneg hr (mass_pos hp).le]

end MaxOrder.Doubles
