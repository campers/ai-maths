module

public import ProductLarge

/-! Small denominators on a dilated interval and a lower bound counting every integer pair. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {R P c l L H D z : ℝ} {p : ℕ}

def denominators (P : ℝ) := Finset.Ioc ⌊P⌋₊ ⌊2*P⌋₊

theorem mem_denominators (hp : 0 < P) :
    p ∈ denominators P ↔ P < p ∧ (p:ℝ) ≤ 2*P := by
  rw [denominators,Finset.mem_Ioc,Nat.floor_lt hp.le,Nat.le_floor_iff (by positivity)]

theorem cannot_cover (hp : 2 ≤ P) (hl : 0 < l) (hg : 1 ≤ l*P) :
    ¬ Count (Region P c l) (l*P^2/4) := by
  intro h
  obtain ⟨f,hf,hc⟩ := h
  have hP : 0 < P := by linarith
  let d := denominators P
  let g (p : ℕ) := f.filter (fun i => i.1=p)
  have h₀ : P/2 ≤ (d.card:ℝ) := by
    have hh : ⌊P⌋₊ ≤ ⌊2*P⌋₊ := Nat.floor_mono (by linarith)
    rw [show d = Finset.Ioc ⌊P⌋₊ ⌊2*P⌋₊ from rfl,Nat.card_Ioc,Nat.cast_sub hh]
    linarith [Nat.lt_floor_add_one (2*P),Nat.floor_le hP.le]
  have hm : ∀ p ∈ d, l*P ≤ ((g p).card:ℝ) := by
    intro p h
    obtain ⟨h₁,h₂⟩ := (mem_denominators hP).mp h
    by_contra! hg'
    have hh : Count (Grid p c l) ((g p).card:ℝ) := by
      refine ⟨(g p).image Prod.snd,?_,Nat.cast_le.mpr Finset.card_image_le⟩
      intro m hm
      exact Finset.mem_image.mpr ⟨(p,m),Finset.mem_filter.mpr ⟨hf ⟨h₁,h₂,hm⟩,rfl⟩,rfl⟩
    obtain ⟨m,hmem,hm'⟩ := grid_escape (hP.trans h₁) hh
      (by nlinarith only [hg',hg,mul_lt_mul_of_pos_left h₁ hl] : ((g p).card:ℝ) < 2*l*p-1)
    exact hm' hmem
  have hb : ∑ p ∈ d, (g p).card ≤ f.card :=
    (Finset.sum_card_fiberwise_eq_card_filter f d Prod.fst).trans_le
      (Finset.card_filter_le _ _)
  have h₃ : (d.card:ℝ)*(l*P) ≤ l*P^2/4 := by
    have hsum := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_sum] at hsum
    have hh := (Finset.sum_le_sum hm).trans (hsum.trans hc)
    simpa only [Finset.sum_const,nsmul_eq_mul] using hh
  linarith only [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ l*P),h₃,
    show 0 < l*P^2 by positivity]

theorem escape (hp : 2 ≤ P) (hl : 0 < l) (hg : 1 ≤ l*P) {A : Set Candidate}
    (h : Count A (l*P^2/8)) : ∃ i ∈ Region P c l, i ∉ A := by
  by_contra! hn
  have hpos : 0 < l*P^2 := by
    have : 0 < P := by linarith
    positivity
  exact cannot_cover (c := c) hp hl hg ((h.restrict (fun _ h => hn _ h)).up (by linarith))

@[expose] def Row (p : ℕ) (z c l R L H : ℝ) : Set ℤ :=
  {m | m ∈ Grid p c l ∧ ∃ (b : ℕ) (a : ℤ), L ≤ b ∧ (b:ℝ) ≤ H ∧
    |z*((m:ℝ)/p)-(a:ℝ)/b| ≤ 2/(b:ℝ)^R}

theorem row_block (hr : 2 < R) (hl : 0 < l) (hL : 1 ≤ L)
    (hz : z ≠ 0) (hd : 1 ≤ D) (hd' : 1 ≤ D*|z|) (hp : L^R ≤ (p:ℝ)) :
    Count (Row p z c l R L (2*L)) (D*(128*(1+|z| *l*L^2)/L^R*p)) := by
  have h₀ := zero_lt_one.trans_le hL
  have hz' := abs_pos.mpr hz
  have hp' : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hp
  let H := 2/L^R
  have hh : 0 < H := by unfold H; positivity
  have h₁ := Count.centres (z*c) (L := 2*L) (by positivity : 0 < 2/(|z| *l+H))
  have h₂ := h₁.bundle (by positivity : 0 ≤ 1+2*(H/|z|)*p)
    (G := fun w => Grid p (w/z) (H/|z|)) (fun _ _ => grid_count hp' _ (by positivity))
  refine (h₂.up ?_).restrict ?_
  · have h₃ : 1+2*(H/|z|)*p ≤ D*(1+2*H*p) := by
      have h₄ : H/|z| ≤ D*H := by
        rw [div_le_iff₀ hz']
        linarith only [mul_le_mul_of_nonneg_left hd' hh.le]
      linarith only [hd,mul_le_mul_of_nonneg_right h₄ hp'.le]
    apply le_trans (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 1+4*(2*L)^2/(2/(|z| *l+H))))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (small_price hr (mul_pos hz' hl) hL hp) (by linarith)
  rintro m ⟨hm,b,a,hb,hu,he⟩
  have hb' : 0 < b := by exact_mod_cast h₀.trans_le hb
  have ht : |z*((m:ℝ)/p)-(a:ℝ)/b| ≤ H := he.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow h₀.le hb (by linarith : 0 ≤ R)))
  refine mem_iUnion₂.mpr ⟨(a:ℝ)/b,⟨?_,a,b,hb',hu,rfl⟩,?_⟩
  · rw [div_div_eq_mul_div]
    have hm' : |(m:ℝ)/p-c| ≤ l := hm
    have hu' : |z*((m:ℝ)/p)-z*c| ≤ |z| *l := by
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left hm' hz'.le
    rw [abs_sub_comm] at ht
    exact (abs_sub_le _ (z*((m:ℝ)/p)) _).trans (by linarith only [ht,hu'])
  · change |(m:ℝ)/p-((a:ℝ)/b)/z| ≤ _
    rw [← mul_div_cancel_left₀ ((m:ℝ)/p) hz,← sub_div,abs_div]
    exact div_le_div_of_nonneg_right ht hz'.le

theorem row_count (hr : 2 < R) (hl : 0 < l) (hL : 1 ≤ L)
    (hz : z ≠ 0) (hd : 1 ≤ D) (hd' : 1 ≤ D*|z|) (hp : H^R ≤ (p:ℝ)) :
    Count (Row p z c l R L H) (D*(fee R (|z| *l) L*p)) := by
  have hz' := abs_pos.mpr hz
  have hl' := mul_pos hz' hl
  have hD := zero_lt_one.trans_le hd
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt H (by norm_num : (1:ℝ)<2)
  have ht := hn.trans_le (le_mul_of_one_le_right (by positivity) hL)
  clear hn
  induction n generalizing L with
  | zero =>
    rw [pow_zero,one_mul] at ht
    have := fee_pos hr hl' hL
    refine (Count.empty (by positivity : 0 ≤ D*(fee R (|z| *l) L*p))).restrict ?_
    rintro m ⟨_,b,_,hb,hb',_⟩
    exact (ht.not_ge (hb.trans hb')).elim
  | succ n ih =>
    rcases lt_or_ge H L with hm|hm
    · have := fee_pos hr hl' hL
      refine (Count.empty (by positivity : 0 ≤ D*(fee R (|z| *l) L*p))).restrict ?_
      rintro m ⟨_,b,_,hb,hb',_⟩
      exact (hm.not_ge (hb.trans hb')).elim
    rw [pow_succ,mul_assoc] at ht
    have h₁ := row_block (p := p) (c := c) hr hl hL hz hd hd'
      ((Real.rpow_le_rpow (by linarith) hm (by linarith : 0 ≤ R)).trans hp)
    have h₂ := ih (by linarith : 1 ≤ 2*L) ht
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (fee_step hr hl' hL) (Nat.cast_nonneg (α := ℝ) p)) hD.le
    rw [add_mul,mul_add] at h
    refine ((h₁.union h₂).up h).restrict ?_
    rintro m ⟨hg,b,a,hb,hu,he⟩
    rcases le_total (b:ℝ) (2*L) with ha|ha
    · exact Or.inl ⟨hg,b,a,hb,ha,he⟩
    · exact Or.inr ⟨hg,b,a,ha,hu,he⟩

@[expose] def Paid (D l R L : ℝ) : Prop :=
  1 ≤ L ∧ fee R l L ≤ l/(128*D^2)

theorem small_budget (hr : 2 < R) (hl : 0 < l) (hz : z ≠ 0) (hd : 1 ≤ D)
    (hd' : 1 ≤ D*|z|) (hu : |z| ≤ D) (h : Paid D (|z| *l) R L)
    (hp : 0 < P) (c : ℝ) :
    Count (Hit z P c l R L (P^R⁻¹)) (l*P^2/32) := by
  have hD := zero_lt_one.trans_le hd
  have hh := fee_pos hr (mul_pos (abs_pos.mpr hz) hl) h.1
  have ha : Count (↑(denominators P) : Set ℕ) (2*P) := by
    refine ⟨_,Subset.rfl,?_⟩
    rw [denominators,Nat.card_Ioc]
    exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.floor_le (by positivity))
  let G (p : ℕ) := (fun m => (p,m)) '' Row p z c l R L (P^R⁻¹)
  have h₀ (p : ℕ) (hmem : p ∈ (↑(denominators P) : Set ℕ)) :
      Count (G p) (D*(fee R (|z| *l) L*(2*P))) := by
    obtain ⟨h₁,h₂⟩ := (mem_denominators hp).mp hmem
    have h₃ := row_count (H := P^R⁻¹) (p := p) (c := c) hr hl h.1 hz hd hd'
      (by rw [Real.rpow_inv_rpow hp.le (by linarith : R ≠ 0)]; exact h₁.le)
    exact (count_image h₃ (fun m => (p,m))).up (by gcongr)
  refine ((ha.bundle (G := G) (by positivity) h₀).up ?_).restrict ?_
  · have h₁ := h.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu hl.le) (by positivity))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
        (by positivity : 0 ≤ 2*P)) hD.le) (by positivity : 0 ≤ 2*P)).trans_eq ?_
    field_simp
    ring
  · rintro ⟨p,m⟩ ⟨⟨hp₁,hp₂,hm⟩,hh'⟩
    exact mem_iUnion₂.mpr ⟨p,(mem_denominators hp).mpr ⟨hp₁,hp₂⟩,m,⟨hm,hh'⟩,rfl⟩

end Sumsets.MulGrid
