module

public import SieveGrids

/-! Localised exclusion of rational approximations at small denominators. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.Sieve

variable {p : ℕ} {c l Z L R H : ℝ}

@[expose] def Hit (p : ℕ) (c l Z R L H : ℝ) : Set ℤ :=
  {m | m ∈ Grid p c l ∧ ∃ (b : ℕ) (a : ℤ), L ≤ b ∧ (b : ℝ) ≤ H ∧
    |Z-((m:ℝ)/p+(a:ℝ)/b)| ≤ 2/(b:ℝ)^R}

@[expose] def fee (R l L : ℝ) : ℝ :=
  128/(1-4/(2:ℝ)^R)*((1+l*L^2)/L^R)

theorem fee_denom (hr : 2 < R) : 0 < 1-4/(2:ℝ)^R := by
  rw [sub_pos,div_lt_one (by positivity)]
  rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hr

theorem fee_pos (hr : 2 < R) (hl : 0 < l) (hL : 1 ≤ L) : 0 < fee R l L := by
  have hh := fee_denom hr
  have hp := zero_lt_one.trans_le hL
  unfold fee
  positivity

theorem small_price (hr : 2 < R) (hl : 0 < l) (hL : 1 ≤ L)
    (h : L^R ≤ (p:ℝ)) :
    (1+4*(2*L)^2/(2/(l+2/L^R))) * (1+2*(2/L^R)*p) ≤
    128*(1+l*L^2)/L^R*p := by
  have hp := zero_lt_one.trans_le hL
  have ht : L^2 ≤ L^R := by simpa using Real.rpow_le_rpow_of_exponent_le hL hr.le
  have h₁ : 1+4*(2*L)^2/(2/(l+2/L^R)) ≤ 17+8*l*L^2 := by
    field_simp
    linarith only [ht]
  have h₂ : 1+2*(2/L^R)*p ≤ 5*p/L^R := by
    field_simp
    linarith only [h]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith only [show 0 ≤ l*L^2*p by positivity,Nat.cast_nonneg (α := ℝ) p,
    show 0 ≤ l*L^2 by positivity]

theorem small_block (hr : 2 < R) (hl : 0 < l) (hL : 1 ≤ L)
    (h : L^R ≤ (p:ℝ)) :
    Count (Hit p c l Z R L (2*L)) (128*(1+l*L^2)/L^R*p) := by
  have hp := zero_lt_one.trans_le hL
  have hp' : 0 < (p : ℝ) := lt_of_lt_of_le (by positivity) h
  have h₁ := Count.centres (Z-c) (L := 2*L) (by positivity : 0 < 2/(l+2/L^R))
  have h₂ := h₁.bundle (by positivity : 0 ≤ 1+2*(2/L^R)*p)
    (G := fun w => Grid p (Z-w) (2/L^R)) (fun _ _ => grid_count hp' _ (by positivity))
  apply (h₂.up (small_price hr hl hL h)).restrict
  rintro m ⟨hm,b,a,hb,hu,he⟩
  have hp'' : 0 < b := by exact_mod_cast hp.trans_le hb
  have ht := he.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Real.rpow_le_rpow hp.le hb (by linarith : 0 ≤ R)))
  refine mem_iUnion₂.mpr ⟨(a:ℝ)/b,⟨?_,a,b,hp'',hu,rfl⟩,?_⟩
  · rw [div_div_eq_mul_div]
    have hh : |(m:ℝ)/p-c| ≤ l := hm
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp ht).1,
      (abs_le.mp ht).2,(abs_le.mp hh).1,(abs_le.mp hh).2])
  · change |(m:ℝ)/p-(Z-(a:ℝ)/b)| ≤ _
    rw [abs_sub_comm,sub_right_comm,sub_sub]
    simpa only [add_comm] using ht

theorem fee_step (hr : 2 < R) (hl : 0 < l) (hL : 1 ≤ L) :
    128*(1+l*L^2)/L^R + fee R l (2*L) ≤ fee R l L := by
  have hp := zero_lt_one.trans_le hL
  have hd := fee_denom hr
  have hd' : 0 < (2:ℝ)^R-4 := sub_pos.mpr ((div_lt_one (by positivity)).mp (sub_pos.mp hd))
  have hh : fee R l (2*L) ≤ 4/(2:ℝ)^R * fee R l L := by
    rw [fee,fee,Real.mul_rpow (by norm_num) hp.le]
    field_simp
    linarith
  apply le_trans (add_le_add le_rfl hh)
  have he : fee R l L*(1-4/(2:ℝ)^R) = 128*(1+l*L^2)/L^R := by
    unfold fee
    field_simp
  linarith only [he]

theorem small_count (hr : 2 < R) (hl : 0 < l) (hL : 1 ≤ L)
    (hu : H^R ≤ (p:ℝ)) :
    Count (Hit p c l Z R L H) (fee R l L * p) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt H (by norm_num : (1:ℝ)<2)
  have ht := hn.trans_le (le_mul_of_one_le_right (by positivity) hL)
  clear hn
  induction n generalizing L with
  | zero =>
    rw [pow_zero,one_mul] at ht
    refine (Count.empty (mul_nonneg (fee_pos hr hl hL).le
      (Nat.cast_nonneg p))).restrict ?_
    rintro m ⟨_,b,_,hb,hb',_⟩
    exact (ht.not_ge (hb.trans hb')).elim
  | succ n ih =>
    rcases lt_or_ge H L with hm|hm
    · refine (Count.empty (mul_nonneg (fee_pos hr hl hL).le
        (Nat.cast_nonneg p))).restrict ?_
      rintro m ⟨_,b,_,hb,hb',_⟩
      exact (hm.not_ge (hb.trans hb')).elim
    rw [pow_succ,mul_assoc] at ht
    have h₁ := small_block (p := p) (c := c) (Z := Z) hr hl hL
      ((Real.rpow_le_rpow (by linarith) hm (by linarith : 0 ≤ R)).trans hu)
    have h₂ := ih (by linarith : 1 ≤ 2*L) ht
    have h := mul_le_mul_of_nonneg_right (fee_step hr hl hL) (Nat.cast_nonneg (α := ℝ) p)
    rw [add_mul] at h
    refine ((h₁.union h₂).up h).restrict ?_
    rintro m ⟨hg,b,a,hb,hb',he⟩
    rcases le_total (b:ℝ) (2*L) with ha|ha
    · exact Or.inl ⟨hg,b,a,hb,ha,he⟩
    · exact Or.inr ⟨hg,b,a,ha,hb',he⟩

theorem low_cut (hP : 0 < l) (hr : 2 < R) :
    ∃ L : ℝ, 1 ≤ L ∧ fee R l L ≤ l/8 := by
  have hu : Tendsto (fun L : ℝ => fee R l L) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_atTop (by linarith : 0 < R)).const_div_atTop (1:ℝ)
    have h₂ := (tendsto_rpow_atTop (sub_pos.mpr hr)).const_div_atTop l
    have ht := (h₁.add h₂).const_mul (128/(1-4/(2:ℝ)^R))
    rw [add_zero,mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    dsimp [fee]
    rw [Real.rpow_sub hL,Real.rpow_two]
    field_simp
  exact ((eventually_ge_atTop 1).and (hu.eventually
    (ge_mem_nhds (by positivity : 0 < l/8)))).exists

@[expose] def half (P ν : ℝ) := 1/(2*P^ν)

theorem reset {κ ν : ℝ} (hr : 2 < R) (hk : 0 < κ) (hg : ν < κ*R) :
    ∀ᶠ P : ℝ in atTop, fee R (half P ν) (P^κ) ≤ half P ν/8 := by
  have h₁ := (tendsto_rpow_atTop (sub_pos.mpr hg)).const_div_atTop (2:ℝ)
  have h₂ := (tendsto_rpow_atTop (mul_pos hk (sub_pos.mpr hr))).const_div_atTop (1:ℝ)
  have ht := (h₁.add h₂).const_mul (128/(1-4/(2:ℝ)^R))
  rw [add_zero,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    eventually_gt_atTop 0] with P hp hP
  have hm : 0 < half P ν := by unfold half; positivity
  have he : fee R (half P ν) (P^κ) =
      (128/(1-4/(2:ℝ)^R) * (2/P^(κ*R-ν)+1/P^(κ*(R-2)))) * half P ν := by
    unfold fee half
    rw [Real.rpow_sub hP,Real.rpow_mul hP.le κ R,Real.rpow_mul hP.le κ (R-2),
      Real.rpow_sub (by positivity) R,Real.rpow_two]
    field_simp
  rw [he,show half P ν/8 = (1/8)*half P ν by ring]
  exact mul_le_mul_of_nonneg_right hp hm.le

end Sumsets.Sieve
