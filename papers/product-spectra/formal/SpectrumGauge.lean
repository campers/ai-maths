module

public import ProductWindowMass
public import ProductSize

/-! A summable allowance for unintended approximations. Every fixed order above two eventually qualifies. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Back Sumsets.Node Sumsets.MulGrid

variable {a X Y R B η z u v : ℝ} {q : ℚ} {c e : Node}

@[expose] def allowance (j : ℕ) : ℝ := 1/(1000000000*((j:ℝ)+1)*(j+2))

theorem allowance_pos (j : ℕ) : 0 < allowance j := by unfold allowance; positivity

theorem allowance_small (j : ℕ) : allowance j ≤ 1/64 := by
  unfold allowance
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem telescope (j : ℕ) :
    allowance j = 1/(1000000000*((j:ℝ)+1))-1/(1000000000*((j:ℝ)+2)) := by
  unfold allowance
  field_simp
  ring

/-- An upper bound on the error of a potential additional approximation. -/
@[expose] def Strong (z : ℝ) (q : ℚ) : Prop :=
  ∀ j : ℕ, (2:ℝ)^j ≤ q.den → |z-(q:ℝ)| ≤ allowance j / (q.den:ℝ)^2

theorem Strong.small (h : Strong z q) :
    |z-(q:ℝ)| ≤ 1/(64*(q.den:ℝ)^2) := by
  rw [← div_div]
  exact (h 0 (by simpa using den q)).trans
    (div_le_div_of_nonneg_right (allowance_small _) (sq_nonneg _))

theorem eventual_gauge (hv : 2 < v) :
    ∀ᶠ B : ℝ in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ B →
      1000000000*((j:ℝ)+1)*(j+2) ≤ B^(v-2) := by
  have hp : 0 < v-2 := by linarith
  have he := tendsto_pow_const_div_const_pow_of_one_lt 2
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hp)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (he.eventually
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/10000000000)))
  filter_upwards [(tendsto_rpow_atTop hp).eventually
    (eventually_ge_atTop (1000000000*((n:ℝ)+1)*(n+2)))] with B hB j hj
  rcases le_or_gt j n with h|h
  · apply le_trans _ hB
    gcongr
  have hl : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hd := hn j h.le
  change (j:ℝ)^2 / ((2:ℝ)^(v-2))^j < 1/10000000000 at hd
  have h₁ := (div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<10000000000)).mp hd
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hj hp.le)
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num)]
  nlinarith only [h₁,hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j)]

theorem power_strong (hv : 2 < v) :
    ∀ᶠ B : ℝ in atTop, ∀ q : ℚ, B ≤ q.den → ∀ z : ℝ,
      |z-(q:ℝ)| ≤ 1/(q.den:ℝ)^v → Strong z q := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventual_gauge hv)
  filter_upwards [eventually_ge_atTop b] with B hB q hq z h j hj
  have hh := hb _ (hB.trans hq) j hj
  have hd := pos q
  rw [Real.rpow_sub hd, Real.rpow_two,le_div_iff₀ (by positivity)] at hh
  rw [allowance,div_div]
  exact h.trans (one_div_le_one_div_of_le (by positivity) hh)

end Sumsets.Spectra.Cut
