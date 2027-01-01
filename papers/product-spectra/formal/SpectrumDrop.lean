module

public import SpectrumRise

/-! A finite descent carries exact cost and score budgets. Its length tends to infinity when needed. -/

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

theorem holds (j : ℕ) (ht : T₀ j ≤ τ₀) : G₀ ≤ K₀ G₀ (j+1) := by
  induction j with
  | zero =>
    rw [h.ok.change,begin_cost,← h.ok.tau_eq]
    have hr := h.ok.step_range 0
    have he := h.ok.fixed_order hr.1 ht (s:=cost x a τ₀)
      (by linarith only [h.ok.base,h.ok.ap,h.ok.lower h.ok.tau_ge])
    rwa [h.ok.fixed h.ok.tau_ge] at he
  | succ j ih =>
    have hg := ih ((h.ok.ordered (Nat.le_succ j)).trans ht)
    apply hg.trans
    rw [h.ok.change G₀ (j+1)]
    apply h.ok.cost_inc
    rw [← h.ok.tau_eq]
    have he := h.ok.fixed_order (h.ok.step_range _).1 ht (s:=cost x a τ₀)
      (by linarith only [h.ok.base,h.ok.ap,h.ok.lower h.ok.tau_ge])
    rwa [h.ok.fixed h.ok.tau_ge] at he

theorem pay (j : ℕ) (hc : K₀ (p.S-u) (j+1) ≤ G₀)
    (hs : p.S ≤ cost x a (T₀ j)+u) : p.S + d*(1+T₀ j) ≤ 2 := by
  have hr := h.ok.step_range j
  rcases le_total τ₀ (T₀ j) with ht|ht
  · exact h.safe ht hr.2 hs
  apply h.near ht
  have he := hc.trans (h.holds j ht)
  unfold finalCost at he
  apply le_of_mul_le_mul_right _ (h.ok.hist_pos (j+1))
  linarith only [he]

theorem carry (j : ℕ) (hc : K₀ (p.S-u) (j+1) ≤ G₀) :
    K₀ ((go x y a (T₀ j) p).S-u) j ≤ G₀ := by
  rw [h.ok.change] at hc
  apply le_trans _ hc
  apply h.ok.cost_inc
  change move x a (T₀ j) p.S-u ≤ _
  have hp := h.ok.len_pos (h.ok.step_range j).1
  rw [move,move,sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [mul_lt_mul_of_pos_left (h.ok.long (h.ok.step_range j).1) h.slack]

theorem score (j : ℕ) (hv : c₀ (j+1)*p.V ≤ b+v) (hp : 0 < v) :
    c₀ j*(go x y a (T₀ j) p).V ≤ b+v := by
  have hlen := h.ok.len_pos (h.ok.step_range j).1
  change c₀ j * (max p.V (T₀ j-y)/length x a (T₀ j)) ≤ _
  rw [← h.ok.step_len j]
  have he : length x a (T₀ j)*c₀ (j+1)*(max p.V (T₀ j-y)/length x a (T₀ j)) =
      c₀ (j+1)*max p.V (T₀ j-y) := by field_simp
  rw [he,mul_max_of_nonneg _ _ (h.ok.hist_pos _).le]
  exact max_le hv (by linarith only [h.ok.balance j,h.ok.second j,hp])

theorem drop (hv : 0 < v) (j : ℕ) (hg : Good b p)
    (hs : p.S ≤ cost x a (T₀ j)+u) (hc : K₀ (p.S-u) (j+1) ≤ G₀)
    (hb : c₀ (j+1)*p.V ≤ b+v) :
    ∃ q, Path.Move E₀ p q ∧ Good b q ∧ q.S ≤ G₀+u ∧ q.V ≤ b+v := by
  have hr := h.ok.step_range j
  have he : E₀ p (go x y a (T₀ j) p) := ⟨hr,h.pay j hc hs,rfl⟩
  have hg' := h.keeps hg hr
  have hc' := h.carry j hc
  have hb' := h.score j hb hv
  induction j generalizing p with
  | zero =>
    rw [begin_cost] at hc'
    rw [history,one_mul] at hb'
    exact ⟨_,⟨_,.refl,he⟩,hg',sub_le_iff_le_add.mp hc',hb'⟩
  | succ j ih =>
    have hm := h.ok.monotone (h.ok.step_range j).1 (h.ok.ordered (Nat.le_succ j))
    have ht : (go x y a (T₀ (j+1)) p).S ≤ cost x a (T₀ j)+u := by
      linarith only [h.contract hr.1 hs,hm,mul_lt_mul_of_pos_right h.ok.ratio₀ h.slack]
    have hj := h.ok.step_range j
    obtain ⟨q,hq,hq'⟩ := ih hg' ht hc' hb' hj ⟨hj,h.pay j hc' ht,rfl⟩
      (h.keeps hg' hj) (h.carry j hc') (h.score j hb' hv)
    exact ⟨q,hq.head he,hq'⟩

theorem descent (hv : 0 < v) (hg : Good b p) (hs : p.S ≤ cost x a W+u) :
    ∃ q, Path.Move E₀ p q ∧ Good b q ∧ q.S ≤ G₀+u ∧ q.V ≤ b+v := by
  obtain ⟨j,hj⟩ := ((h.ok.vanishes.comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_lt_nhds hv)).exists
  apply h.drop hv j hg
  · exact hs.trans (add_le_add_left
      (h.ok.monotone (h.ok.step_range j).1 (h.ok.step_range j).2) u)
  · exact le_trans (h.ok.cost_inc _ (sub_le_iff_le_add.mpr hs)) (h.ok.start_bound _)
  exact (mul_le_of_le_one_right (h.ok.hist_pos _).le hg.2.2).trans
    ((show c₀ (j+1) < v from hj).le.trans (le_add_of_nonneg_left h.ok.bp))

end Room
end Sumsets.Spectra.Duo
