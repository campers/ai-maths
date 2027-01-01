module

public import ProductPairs
public import SieveChoice

/-! A missing block gives a uniform lower bound for the denominator in each band. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {P S T F R t B κ κ' z c l : ℝ} {N : ℕ}

/-- T is the ratio of neighbouring band endpoints. The three inequalities
reserve a power for the divisor bound, the height restriction and the error. -/
structure Room (S T F t P κ κ' : ℝ) (N : ℕ) : Prop where
  bands : Bands S T F P κ N
  pt : 0 < t
  lt : t < F
  spare : T^11 ≤ S^(F-2)
  height : P^κ * T^8 ≤ P^κ'
  error : T*(T^8)^t ≤ S^(F-t)
  divisors : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ P*P^κ*T^2 → (n.divisors.card:ℝ) ≤ T

theorem min_height (h : Room S T F t P κ κ' N) (hp : 1 < P)
    (hm : Miss z P κ' t) (hl : S ≤ B) (hu : B ≤ P^κ)
    (q : ℚ) (hq : |z-(q:ℝ)| ≤ T/B^F) :
    B*T^8/P ≤ (q.den:ℝ) := by
  have hP := zero_lt_one.trans hp
  have hS := zero_lt_one.trans_le h.bands.1
  have ht := zero_lt_one.trans h.bands.2.1
  have hb := hS.trans_le hl
  have hd : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
  by_contra! hg
  have hl' := (lt_div_iff₀ hP).mp hg
  have hu' : (q.den:ℝ) < P^(κ'-1) := by
    rw [Real.rpow_sub hP,Real.rpow_one]
    exact hg.trans_le (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hu (by positivity)).trans h.height) hP.le)
  have hk : 1 < κ' := by
    by_contra! hh
    have hw := Real.rpow_le_rpow_of_exponent_le hp.le (sub_nonpos.mpr hh)
    rw [Real.rpow_zero] at hw
    exact hu'.not_ge (hw.trans hd)
  apply hm hk
  refine ⟨q,hu'.le,hq.trans ?_⟩
  have he := h.error.trans (Real.rpow_le_rpow hS.le hl (sub_pos.mpr h.lt).le)
  rw [Real.rpow_sub hb,le_div_iff₀ (by positivity)] at he
  rw [mul_comm (q.den:ℝ)] at hl'
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl'.le h.pt.le)
    ht.le).trans ?_
  rw [Real.mul_rpow hb.le (by positivity)]
  exact le_trans (le_of_eq (by ring)) he

theorem band_price (h : Room S T F t P κ κ' N) (hp : 0 < P) (hl : S ≤ B) :
    (3*(P*B*T^2)/(B*T^8/P) + 12*(P*B*T^2)^2*(T/B^F))*T^2 ≤ 15*P^2/T^4 := by
  have hs := zero_lt_one.trans_le h.bands.1
  have hb := hs.trans_le hl
  have ht := zero_lt_one.trans h.bands.2.1
  have hc := h.spare.trans (Real.rpow_le_rpow hs.le hl (sub_pos.mpr h.bands.2.2.1).le)
  rw [Real.rpow_sub hb,Real.rpow_two,le_div_iff₀ (by positivity)] at hc
  have he : 12*(P*B*T^2)^2*(T/B^F) ≤ 12*P^2/T^6 := by
    field_simp
    linarith only [hc]
  rw [show 3*(P*B*T^2)/(B*T^8/P)=3*P^2/T^6 by field_simp]
  exact (mul_le_mul_of_nonneg_right (add_le_add_right he _) (sq_nonneg T)).trans_eq
    (by field_simp;ring)

theorem band_count (h : Room S T F t P κ κ' N) (hp : 1 < P)
    (hm : Miss z P κ' t) (hl : S ≤ B) (hu : B ≤ P^κ) :
    Count (⋃ w ∈ Strip z (P*B*T^2) (T/B^F), Lifts w) (15*P^2/T^4) := by
  have hP := zero_lt_one.trans hp
  have hb := zero_lt_one.trans_le (h.bands.1.trans hl)
  have ht := zero_lt_one.trans h.bands.2.1
  refine (slope_count (by positivity) ht.le (by positivity) (by positivity)
    ?_ (min_height h hp hm hl hu)).up (band_price h hP hl)
  intro n hn h₁
  exact h.divisors n hn (h₁.trans (by gcongr))

theorem band_room (hf : 2 < F) (hr : F < R) (ht : 0 < t) (ht' : t < F)
    (hk : 0 < κ) (hg : κ < κ') (hl : 0 < l) (D : ℝ) :
    ∃ N : ℕ, ∀ᶠ P : ℝ in atTop, ∃ S T : ℝ, S^R=P ∧ Room S T F t P κ κ' N ∧
      D < T ∧ (N:ℝ)*(15*P^2/T^4) ≤ l*P^2/32 := by
  have hr' : 0 < R := by linarith
  let a := R⁻¹*(F-2)/11
  let b := (κ'-κ)/8
  let c := R⁻¹*(F-t)/(1+8*t)
  let e := min a (min b c)
  have he : 0 < e := lt_min (div_pos (mul_pos (by positivity) (sub_pos.mpr hf))
    (by norm_num)) (lt_min (div_pos (sub_pos.mpr hg) (by norm_num))
    (div_pos (mul_pos (by positivity) (sub_pos.mpr ht')) (by positivity)))
  have he₁ : e*11 ≤ R⁻¹*(F-2) := (le_div_iff₀ (by norm_num : (0:ℝ)<11)).mp
    (min_le_left a (min b c))
  have he₂ : κ+e*8 ≤ κ' := by
    have := (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mp
      ((min_le_right a (min b c)).trans (min_le_left b c))
    change e*8 ≤ κ'-κ at this
    linarith
  have he₃ : e+e*8*t ≤ R⁻¹*(F-t) := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+8*t)).mp
      ((min_le_right a (min b c)).trans (min_le_right b c))
    change e*(1+8*t) ≤ _ at h
    linarith only [h]
  obtain ⟨N,hN⟩ := exists_nat_gt (κ/e)
  refine ⟨N,?_⟩
  have htend := tendsto_rpow_atTop he
  filter_upwards [eventually_gt_atTop 1,htend.eventually (eventually_gt_atTop D),
    htend.eventually (eventually_ge_atTop (480*N/l)),
    divisors_eventually (by positivity : 0 < 1+κ+e*2) he] with P hp hD h₀ hdiv
  have hp' := zero_lt_one.trans hp
  have hT := Real.one_lt_rpow hp he
  have h₁ : (P^e)^11 ≤ (P^R⁻¹)^(F-2) := by
    rw [← Real.rpow_mul hp'.le,← Real.rpow_mul_natCast hp'.le]
    apply Real.rpow_le_rpow_of_exponent_le hp.le
    simpa using he₁
  refine ⟨P^R⁻¹,P^e,Real.rpow_inv_rpow hp'.le hr'.ne',
    ⟨⟨Real.one_le_rpow hp.le (by positivity),hT,hf,?_,?_⟩,ht,ht',h₁,?_,?_,?_⟩,hD,?_⟩
  · exact (pow_le_pow_right₀ hT.le (by norm_num : 4 ≤ 11)).trans h₁
  · rw [← Real.rpow_mul_natCast hp'.le]
    exact Real.rpow_lt_rpow_of_exponent_lt hp (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hN)
  · rw [← Real.rpow_mul_natCast hp'.le,← Real.rpow_add hp']
    apply Real.rpow_le_rpow_of_exponent_le hp.le
    simpa using he₂
  · rw [← Real.rpow_mul_natCast hp'.le,← Real.rpow_mul hp'.le,← Real.rpow_add hp',
      ← Real.rpow_mul hp'.le]
    apply Real.rpow_le_rpow_of_exponent_le hp.le
    simpa using he₃
  · rw [Real.rpow_add hp',Real.rpow_add hp',Real.rpow_one,Real.rpow_mul hp'.le,
      Real.rpow_two] at hdiv
    exact hdiv
  · have hh : 480*(N:ℝ)/l ≤ (P^e)^4 :=
      h₀.trans (le_self_pow₀ hT.le (by norm_num))
    rw [div_le_iff₀ hl] at hh
    field_simp
    linarith only [hh]

end Sumsets.MulGrid
