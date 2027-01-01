module

public import ProductBands

/-! A hit at a large denominator determines two bounded nonzero integers. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {P S T F R t B κ κ' z c l L H : ℝ} {N p b : ℕ} {m a : ℤ}

@[expose] def Region (P c l : ℝ) : Set Candidate :=
  {i | P < i.1 ∧ (i.1:ℝ) ≤ 2*P ∧ i.2 ∈ Grid i.1 c l}

@[expose] def Hit (z P c l R L H : ℝ) : Set Candidate :=
  {i | i ∈ Region P c l ∧ ∃ (b : ℕ) (a : ℤ), L ≤ b ∧ (b:ℝ) ≤ H ∧
    |z*((i.2:ℝ)/i.1)-(a:ℝ)/b| ≤ 2/(b:ℝ)^R}

@[expose] def threshold (z c l : ℝ) :=
  max (max (2/l) (1/|z|)) (max (2*(|c|+l)) (4*|z| *(|c|+l)))

theorem in_strip (h : Room S T F t P κ κ' N) (hp : 1 < P) (hl : S ≤ B)
    (hc : 2*l < |c|) (hz : z ≠ 0) (hl' : 0 < l) (ht : threshold z c l < T)
    (hm : (p,m) ∈ Region P c l) (hb : B ≤ b) (hu : (b:ℝ) ≤ T*B)
    (he : |z*((m:ℝ)/p)-(a:ℝ)/b| ≤ 2/(b:ℝ)^F) :
    ((p:ℤ)*a,m*(b:ℤ)) ∈ Strip z (P*B*T^2) (T/B^F) := by
  have hP := zero_lt_one.trans hp
  have hS := h.bands.1
  have hT := h.bands.2.1
  have hT' := zero_lt_one.trans hT
  have hB := zero_lt_one.trans_le (hS.trans hl)
  have hF : 0 < F := by linarith [h.bands.2.2.1]
  have hB' := hB.trans_le hb
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄⟩ := (show
      (2/l < T ∧ 1/|z| < T) ∧ 2*(|c|+l) < T ∧ 4*|z| *(|c|+l) < T by
      simpa only [threshold,max_lt_iff] using ht)
  have ht' : T/B^F < |z| := by
    have h₁ := h.spare.trans (Real.rpow_le_rpow (zero_le_one.trans hS) hl
      (sub_pos.mpr h.bands.2.2.1).le)
    have h₂ : T^2 ≤ B^F := (pow_le_pow_right₀ hT.le (by norm_num : 2 ≤ 11)).trans
      (h₁.trans (Real.rpow_le_rpow_of_exponent_le (hS.trans hl) (by linarith)))
    refine (div_le_div_of_nonneg_left hT'.le (by positivity) h₂).trans_lt ?_
    rw [show T/T^2=1/T by field_simp]
    exact (div_lt_iff₀ hT').mpr (by rw [mul_comm];exact (div_lt_iff₀ (abs_pos.mpr hz)).mp ht₂)
  obtain ⟨h₀,h₁,h₂⟩ := hm
  change P < (p:ℝ) at h₀
  change (p:ℝ) ≤ 2*P at h₁
  change |(m:ℝ)/p-c| ≤ l at h₂
  have hp' := hP.trans h₀
  have h₃ : l ≤ |(m:ℝ)/p| := by
    linarith only [hc,h₂,abs_sub_comm c ((m:ℝ)/p),abs_sub_abs_le_abs_sub c ((m:ℝ)/p)]
  have h₄ : |(m:ℝ)/p| ≤ |c|+l := by linarith only [h₂,abs_sub_abs_le_abs_sub ((m:ℝ)/p) c]
  have hm' := abs_pos.mp (hl'.trans_le h₃)
  have h₅ : (m:ℝ) ≠ 0 := fun he => hm' (by rw [he,zero_div])
  let u : ℤ := p*a
  let v : ℤ := m*b
  have hv : (v:ℝ) ≠ 0 := by
    unfold v
    push_cast
    exact mul_ne_zero h₅ hB'.ne'
  have ha : |z-(u:ℝ)/v| ≤ T/B^F := by
    have he' := he.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow hB.le hb hF.le))
    rw [show z-(u:ℝ)/v = (z*((m:ℝ)/p)-(a:ℝ)/b)/((m:ℝ)/p) by
      unfold u v; push_cast; field_simp,abs_div,div_le_iff₀ (abs_pos.mpr hm')]
    refine he'.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (((div_lt_iff₀ hl').mp ht₁).le.trans
      (mul_le_mul_of_nonneg_left h₃ hT'.le)) (by positivity)
  have hu₀ := ha.trans_lt ht'
  have hu' : u ≠ 0 := by
    intro hu
    rw [hu,Int.cast_zero,zero_div,sub_zero] at hu₀
    exact (lt_irrefl _ hu₀)
  have hv₁ : |(v:ℝ)| ≤ (|c|+l)*(2*P)*(T*B) := by
    rw [show (v:ℝ) = ((m:ℝ)/p)*p*b by unfold v;push_cast; rw [div_mul_cancel₀ _ hp'.ne'],
      abs_mul,abs_mul,abs_of_pos hp',abs_of_pos hB']
    exact mul_le_mul (mul_le_mul h₄ h₁ hp'.le (by positivity)) hu hB'.le (by positivity)
  refine ⟨hu',by exact_mod_cast hv,?_,?_,ha⟩
  · change |(u:ℝ)| ≤ _
    have h₆ : |(u:ℝ)/v| ≤ 2*|z| := by
      linarith only [hu₀,abs_sub_comm z ((u:ℝ)/v),abs_sub_abs_le_abs_sub ((u:ℝ)/v) z]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hv)] at h₆
    refine h₆.trans ((mul_le_mul_of_nonneg_left hv₁ (by positivity)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right ht₄.le (show 0 ≤ P*B*T by positivity)]
  · exact hv₁.trans (by
      linarith only [mul_le_mul_of_nonneg_right ht₃.le (show 0 ≤ P*B*T by positivity)])

theorem large_count (h : Room S T F t P κ κ' N) (hp : 1 < P)
    (hm : Miss z P κ' t) (hc : 2*l < |c|) (hz : z ≠ 0) (hl : 0 < l)
    (ht : threshold z c l < T) :
    Count (Hit z P c l F S (P^κ)) ((N:ℝ)*(15*P^2/T^4)) := by
  let U := (↑(Finset.range N) : Set ℕ) ∩ {i | T^i*S ≤ P^κ}
  have hu : Count U N := ⟨Finset.range N,inter_subset_left,by simp⟩
  let G (i : ℕ) := ⋃ w ∈ Strip z (P*(T^i*S)*T^2) (T/(T^i*S)^F), Lifts w
  have h₀ := zero_lt_one.trans h.bands.2.1
  have hg := hu.bundle (G := G) (by positivity : 0 ≤ 15*P^2/T^4)
    (fun i hi => band_count h hp hm (h.bands.lower i) hi.2)
  refine hg.restrict ?_
  rintro ⟨p,m⟩ ⟨hm',b,a,hb,hb',he⟩
  obtain ⟨i,hi,hl',hu'⟩ := h.bands.locate hb hb'
  exact mem_iUnion₂.mpr ⟨i,⟨hi,hl'.trans hb'⟩,
    mem_iUnion₂.mpr ⟨_,in_strip h hp (h.bands.lower i) hc hz hl ht hm' hl' hu' he,a,b,rfl,rfl⟩⟩

theorem large_budget (hf : 2 < F) (hr : F < R) (ht : 0 < t) (ht' : t < F)
    (hk : 0 < κ) (hg : κ < κ') (hl : 0 < l) (hc : 2*l < |c|) (hz : z ≠ 0) :
    ∀ᶠ P : ℝ in atTop, Miss z P κ' t →
    Count (Hit z P c l F (P^R⁻¹) (P^κ)) (l*P^2/32) := by
  obtain ⟨N,hN⟩ := band_room hf hr ht ht' hk hg hl (threshold z c l)
  filter_upwards [hN,eventually_gt_atTop 1] with P h hp hm
  obtain ⟨S,T,hS,h,ht₁,h₁⟩ := h
  rw [← hS,Real.rpow_rpow_inv (zero_le_one.trans h.bands.1)
    (by linarith : R ≠ 0),hS]
  exact (large_count h hp hm hc hz hl ht₁).up h₁

end Sumsets.MulGrid
