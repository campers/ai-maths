module

public import ProductNatural
public import SpectrumTheoremTwo
public import Mathlib.Data.Nat.Find

/-! Identify the largest index of (19) before invoking the exceptional count. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N n : ℕ}

theorem fits_iff (h : 66822 ≤ N) :
    fits N n ↔ 1 ≤ n ∧ elapsed n 1 (cOf N) ≤ qOf N := by
  have hc := (large (show (66822:ℝ) ≤ N by exact_mod_cast h)).1
  constructor
  · rintro ⟨hn,d,hd,he,hq⟩
    have H : Cross (cOf N) d 1 n :=
      ⟨hc,⟨hd.1.le,hd.2.le⟩,full_param,hn,sub_eq_zero.mpr he⟩
    exact ⟨hn,by rwa [elapsed,H.delta_eq]⟩
  rintro ⟨hn,hq⟩
  have H := standard hc hn
  exact ⟨hn,_,⟨H.lo (Or.inr rfl),H.hi⟩,sub_eq_zero.mp H.root,hq⟩

/-- The choice is finite even without assuming monotonicity of the times. -/
theorem last_exists (h : 66822 ≤ N) : ∃ n, last N n := by
  classical
  obtain ⟨hc,hq,_⟩ := large (show (66822:ℝ) ≤ N by exact_mod_cast h)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (qOf N) ell_gt
  have bound {j} (hj : fits N j) : j ≤ k := by
    obtain ⟨hi,ht⟩ := (fits_iff h).mp hj
    have hh := time_lower (standard hc hi).rate full_param j
    by_contra! hl
    exact hk.not_ge ((pow_le_pow_right₀ ell_gt.le hl.le).trans (hh.trans ht))
  have hf : fits N 1 := (fits_iff h).mpr ⟨le_rfl,(first_short hc).le.trans hq⟩
  exact ⟨Nat.findGreatest (fits N) k,Nat.findGreatest_spec (bound hf) hf,
    fun _ hj => Nat.le_findGreatest (bound hj) hj⟩

/-- For a shorter first jump, n+1 steps yield an eliminant at n. -/
theorem shortened (h : 66822 ≤ N) (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ≠ 1)
    (H : Drive second (dim N) (cOf N) θ (n+1)) :
    ∃ (a b r c : ℚ) (s : ℝ), Root N n a b r c s := by
  have hN : (66822:ℝ) ≤ N := by exact_mod_cast h
  obtain ⟨_,_,_,_,c,_,G,_⟩ := from_drive h H
  have hc : cOf N = (c:ℝ) := by simp [G.input,cOf]
  have hd := drive_cross H (large hN).1
  have ht := hd.quadratic
  rw [hc] at ht
  obtain ⟨hl,hu⟩ := partner_bounds hN H
  refine ⟨1,8,shift c n,c,_,h,G.input,G.cap,hn,Or.inr ⟨rfl,rfl,rfl⟩,
    ⟨(pow_le_pow_right₀ ell_gt.le (Nat.le_succ n)).trans hl,?_⟩,hd.rate,
    (H.drop n).2.2.trans_le (H.drop n).2.1,ht,shifted H hc rfl hθ⟩
  rw [pow_succ] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left (show second.ell ≤ 5 by rw [ell_value];norm_num)
    (pow_pos ell_pos n).le]

/-- The ordinary branch includes equality at ℓPₙ. The next P is strictly too large. -/
theorem at_last (h : 66822 ≤ N) (hN : last N n) :
    ∃ (a b r c : ℚ) (s : ℝ), Root N n a b r c s := by
  have hr : (66822:ℝ) ≤ N := by exact_mod_cast h
  obtain ⟨hc,_,he⟩ := large hr
  obtain ⟨hn,hl⟩ := (fits_iff h).mp hN.1
  have hu : qOf N < elapsed (n+1) 1 (cOf N) := by
    by_contra! hh
    exact Nat.not_succ_le_self n (hN.2 (n+1) ((fits_iff h).mpr ⟨by omega,hh⟩))
  rcases le_or_gt (qOf N) (second.ell*elapsed n 1 (cOf N)) with hq|hq
  · have H := (standard hc hn).drive (Or.inr rfl) zero_lt_one (hl.trans_eq he.symm)
      (by rw [he,factor,ite_eq_left rfl];exact hq)
    rw [← of_selected hr ⟨n,1,H⟩] at H
    obtain ⟨m,a,b,r,c,s,G,hm⟩ := from_drive h H
    rw [← (hm rfl).1]
    exact ⟨a,b,r,c,s,G⟩
  obtain ⟨θ,ht,htime⟩ := transition hc hn hq hu
  have H := (cross hc (Ioo_subset_Icc_self ht) (n:=n+1) (by omega) (Or.inl (by omega))).drive
    (Or.inl (by omega)) ht.1 (htime.trans he.symm).le
    (by rw [he,factor,ite_eq_right ht.2.ne,one_mul];exact htime.ge)
  rw [← of_selected hr ⟨n+1,θ,H⟩] at H
  exact shortened h hn ht.2.ne H

theorem degree_at_last (h : 66822 ≤ N) (hn : last N n) :
    (0 < fieldDegree N ∧ fieldDegree N ≤ 2*n) ∧ (fieldDegree N ≠ 2*n → drops N) := by
  obtain ⟨a,b,r,c,s,G⟩ := at_last h hn
  have hd : exponent N = fieldDegree N := (interpretation.2 N h).2
  rw [← hd]
  refine ⟨G.cap_degree,fun he => ⟨h,?_⟩⟩
  dsimp only
  rw [← G.input]
  have ht := G.elapsed
  rw [ell_value] at ht
  exact ⟨n,a,b,r,G.index,G.branch,ht.1,ht.2,G.poly,he⟩

theorem indexed (c : Count) : IndexedLaw := by
  classical
  have hx (M : ℕ) : ∃ n, 66822 ≤ M → last M n := by
    by_cases h : 66822 ≤ M
    · obtain ⟨n,hn⟩ := last_exists h
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun hm => False.elim (h hm)⟩
  choose n hn using hx
  refine ⟨n,?_,?_⟩
  · intro N h
    refine ⟨?_,(degree_at_last h (hn N h)).1⟩
    intro j
    exact ⟨fun hj => le_antisymm ((hn N h).2 j hj.1) (hj.2 _ (hn N h).1),
      fun he => he.symm ▸ hn N h⟩
  obtain ⟨B,hB,hc⟩ := c
  refine ⟨B,hB,fun Y hY => le_trans ?_ (hc Y hY)⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro N hN
  obtain ⟨hl,he⟩ := Finset.mem_filter.mp hN
  obtain ⟨h,hu⟩ := Finset.mem_Icc.mp hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,
    (degree_at_last h (hn N h)).2 he⟩

end Sumsets.Spectra.IntegerFamily.Distribution
