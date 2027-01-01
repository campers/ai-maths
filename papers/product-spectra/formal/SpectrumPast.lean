module

public import SpectrumVisit
public import SpectrumIdentity

/-! A finite backward history below a visit. No limit or uniformity in the history length is used here. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s e l M : ℝ} {T L S U : ℕ → ℝ}

structure Test (W x y a b : ℝ) (T L S U : ℕ → ℝ) : Prop where
  ok : Allowed W x y a b
  high : High T W
  range : ∃ l M, RangeBounds T L l M
  costs : Costs T L S
  scores : Scores T L U y
  visits : Low U b
  floor : ∀ d, 0 ≤ d → d < a → ∀ᶠ i in atTop, x+d*L i ≤ T i

namespace Test
variable (h : Test W x y a b T L S U)
include h

theorem step (i : ℕ) : 1 < T i ∧ T i ≤ L i := by
  obtain ⟨_,_,hr⟩ := h.range
  exact ⟨hr.low i,(hr.2 i).2.1⟩

theorem pos (i : ℕ) : 0 < L i := zero_lt_one.trans ((h.step i).1.trans_le (h.step i).2)

theorem band (i : ℕ) : S i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,_,hr⟩ := h.range
  exact h.costs.bounds hr i

theorem past_step (i : ℕ) (hf : x+d*L i ≤ T i) :
    d*L i + (S i + x - 1) ≤ S (i+1)*L i := by
  rw [h.costs.2]
  linarith only [hf]

theorem cost_floor (hd : 0 ≤ d) (ha : d < a) : ∀ᶠ i in atTop, d ≤ S i := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.floor d hd ha)
  filter_upwards [eventually_gt_atTop k] with i hi
  cases i with
  | zero => omega
  | succ i =>
    apply le_of_mul_le_mul_right _ (h.pos i)
    linarith only [h.past_step i (hk _ (by omega)),h.ok.base,(h.band i).1]

theorem backward {N : ℕ} (hd : 0 ≤ d) (hu : x < u)
    (hh : ∀ i ≥ N, x+d*L i ≤ T i ∧ T i ≤ u) (k : ℕ) :
    ∀ i ≥ N, U (i+k) ≤ v → ∃ R : ℝ, 0 < R ∧ history u x y d v k ≤ R ∧
      R*U i ≤ v ∧ partialCost u x y d v k+(S i-d)*R ≤ S (i+k) := by
  induction k with
  | zero =>
    intro i _ he
    refine ⟨1,one_pos,by rw [history],by simpa using he,?_⟩
    simp [partialCost]
  | succ k ih =>
    intro i hi hv
    rw [show i+(k+1)=i+1+k by omega] at hv ⊢
    obtain ⟨R,hR,hc,hU,hS⟩ := ih (i+1) (by omega) hv
    obtain ⟨hf,ht⟩ := hh i hi
    let R' := R/L i
    have hr : 0 < R' := div_pos hR (h.pos i)
    have he : R'*L i = R := div_mul_cancel₀ _ (h.pos i).ne'
    have h₀ : d*R ≤ R'*(T i-x) := by
      linarith only [mul_le_mul_of_nonneg_left hf hr.le,congrArg (d * ·) he]
    have h₁ : R'*max (U i) (T i-y) ≤ v := by
      rw [← h.scores.2,mul_comm (U _) (L i),← mul_assoc,he]
      exact hU
    have h₂ := (mul_le_mul_of_nonneg_left (le_max_right (U i) (T i-y)) hr.le).trans h₁
    have h₃ : history u x y d v (k+1) ≤ R' := by
      rw [history]
      refine max_le ((div_le_iff₀ (sub_pos.mpr hu)).mpr ?_)
        ((div_le_iff₀ (sub_pos.mpr h.ok.xy)).mpr ?_)
      · linarith only [mul_le_mul_of_nonneg_left hc hd,h₀,mul_le_mul_of_nonneg_left ht hr.le]
      linarith only [mul_le_mul_of_nonneg_left hc hd,h₀,h₂]
    refine ⟨R',hr,h₃,(mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le).trans h₁,?_⟩
    have h₄ : d*R+(S i+x-1)*R' ≤ S (i+1)*R := by
      rw [← he]
      linarith only [mul_le_mul_of_nonneg_right (h.past_step i hf) hr.le]
    rw [add_step]
    linarith only [h₄,hS,mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ x-1+d by linarith only [h.ok.base,hd])]

end Test
end Sumsets.Spectra.Duo
