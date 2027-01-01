module

public import SieveLarge

/-! Uniform choices of the large denominator bands and the exclusion budgets. -/

public section
noncomputable section
open Filter Set
open scoped Topology
namespace Sumsets.Sieve

variable {p : ℕ} {P T F R κ ν l L Z c t : ℝ}

theorem bands_eventually (hf : 2 < F) (hr : F < R) (hl : 0 < l) (κ : ℝ) :
    ∃ N : ℕ, ∀ᶠ P : ℝ in atTop, ∃ S T : ℝ, S^R = P ∧ Bands S T F P κ N ∧
      ∀ p : ℕ, P < p → (N:ℝ)*(1+4*p/T^2) ≤ l*p/8 := by
  have hr' : 0 < R := by linarith
  let e := R⁻¹*(F-2)/4
  have he : 0 < e := div_pos (mul_pos (inv_pos.mpr hr') (sub_pos.mpr hf)) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (κ/e)
  refine ⟨N,?_⟩
  have ht := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_rpow_atTop he)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (16*N/l),
    ht.eventually (eventually_ge_atTop (64*N/l))] with P hp h₁ h₂
  have hp' := zero_lt_one.trans hp
  refine ⟨P^R⁻¹,P^e,Real.rpow_inv_rpow hp'.le hr'.ne',
    ⟨Real.one_le_rpow hp.le (by positivity),Real.one_lt_rpow hp he,hf,?_,?_⟩,?_⟩
  · rw [← Real.rpow_mul hp'.le,← Real.rpow_mul_natCast hp'.le]
    unfold e
    norm_num
  · rw [← Real.rpow_mul_natCast hp'.le]
    exact Real.rpow_lt_rpow_of_exponent_lt hp (by rwa [mul_comm,← div_lt_iff₀ he])
  · intro p h₃
    change 64*(N:ℝ)/l ≤ (P^e)^2 at h₂
    have hh := (div_le_iff₀ hl).mp (h₁.trans h₃.le)
    have hu := (div_le_iff₀ hl).mp h₂
    have h₄ : (N:ℝ)*(4*p/(P^e)^2) ≤ l*p/16 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) p)]
    linarith only [hh,h₄]

@[expose] def Risk (p : ℕ) (c l Z R L P ν F : ℝ) : Set ℤ :=
  {m | m ∈ Grid p c l ∧ ∃ (b : ℕ) (a : ℤ), L ≤ b ∧ (b:ℝ) ≤ P^(ν/F) ∧
    |Z-((m:ℝ)/p+(a:ℝ)/b)| ≤ 1/(b:ℝ)^R + 1/P^ν}

theorem risk_split {S : ℝ} (hf : 2 < F) (hr : F < R) (hL : 1 ≤ L) (hp : 1 < P)
    (_hs : 1 ≤ S) (he : S^R=P) (hv : 1 ≤ ν) :
    Risk p c l Z R L P ν F ⊆ Hit p c l Z R L S ∪ Hit p c l Z F S (P^(ν/F)) := by
  have hp' := zero_lt_one.trans hp
  have hf' : 0 < F := by linarith
  rintro m ⟨hm,b,a,hb,hu,ha⟩
  have hb₁ := hL.trans hb
  have hb' := zero_lt_one.trans_le hb₁
  rcases le_total (b:ℝ) S with h|h
  · refine Or.inl ⟨hm,b,a,hb,h,ha.trans ?_⟩
    have h₁ := Real.rpow_le_rpow hb'.le h (by linarith : 0 ≤ R)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hp.le hv
    rw [he] at h₁
    rw [Real.rpow_one] at h₂
    rw [show (2:ℝ)/(b:ℝ)^R = 1/(b:ℝ)^R+1/(b:ℝ)^R by ring]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (h₁.trans h₂))
  · refine Or.inr ⟨hm,b,a,h,hu,ha.trans ?_⟩
    have h₁ := Real.rpow_le_rpow_of_exponent_le hb₁ hr.le
    have h₂ := Real.rpow_le_rpow hb'.le hu hf'.le
    rw [← Real.rpow_mul hp'.le,div_mul_cancel₀ _ hf'.ne'] at h₂
    rw [show (2:ℝ)/(b:ℝ)^F = 1/(b:ℝ)^F+1/(b:ℝ)^F by ring]
    exact add_le_add (one_div_le_one_div_of_le (by positivity) h₁)
      (one_div_le_one_div_of_le (by positivity) h₂)

@[expose] def Ready (l L R F : ℝ) : Prop :=
  1 ≤ L ∧ 2 < F ∧ F < R ∧ fee R l L ≤ l/8

theorem budget (h : Ready l L R F) (hl : 0 < l) (hl' : 2*l < 1)
    (hv : 1 ≤ ν) (ht : 0 < t) (ht' : t < F) (Z c : ℝ) :
    ∃ M : ℝ, ∀ᶠ P : ℝ in atTop, ∃ A : Set ℕ, Count A M ∧
      ∀ p : ℕ, p.Prime → P < p → p ∉ A → Miss Z P (ν/F) t →
        Count (Risk p c l Z R L P ν F) (l*p/4) := by
  obtain ⟨hL,hf,hr,hf'⟩ := h
  obtain ⟨N,hN⟩ := bands_eventually hf hr hl (ν/F)
  refine ⟨N*(5*(ν/F)),?_⟩
  filter_upwards [hN,eventually_gt_atTop 1,(tendsto_rpow_atTop
    (sub_pos.mpr ht')).eventually (eventually_ge_atTop 2)] with P hh hP hu
  obtain ⟨S,T,he,hb,h₂⟩ := hh
  refine ⟨BadPrimes Z P (ν/F) S F,bad_count hb hP (div_nonneg (by linarith)
    (by linarith)),fun p hp hg hn hm => ?_⟩
  have hc := clean_of_miss hP hb.1 ht ht' hu hm hp hg hn
  have h₁ := small_count (Z := Z) (c := c) (hf.trans hr) hl hL (he.le.trans hg.le)
  have h₃ := hit_large (c := c) hb hl' hp hc
  refine ((h₁.union h₃).restrict (risk_split hf hr hL hP hb.1 he hv)).up ?_
  linarith only [h₂ p hg,mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg (α := ℝ) p)]

end Sumsets.Sieve
