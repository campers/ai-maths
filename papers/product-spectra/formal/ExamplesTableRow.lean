module

public import ExamplesTableQuestion
public import ExamplesTableSwitch
public import SpectrumDegreeCap

/-! Two consecutive switch tests select the two explicit degree bounds for a row. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a θ φ : ℝ} {i j n m : ℕ}

theorem partial_drive (hn : 1 ≤ n) (h : 66822 ≤ N)
    (hl : 0 < errorAt n second.ell N) (hu : errorAt (n+1) 1 N < 0) :
    ∃ θ ∈ Ioo (0:ℝ) 1, Drive second (dim N) (cOf N) θ (n+1) := by
  rw [errorAt,sub_pos] at hl
  rw [errorAt,sub_neg,one_mul] at hu
  have hc := large h
  obtain ⟨θ,he,ht⟩ := transition hc.1 hn hl hu
  have hx := cross hc.1 (Ioo_subset_Icc_self he) (n:=n+1) (by omega) (Or.inl (by omega))
  have H := hx.drive (Or.inl (by omega)) he.1 (by rw [hc.2.2];exact ht.le)
    (by rw [hc.2.2,factor,ite_eq_right he.2.ne,one_mul];exact ht.ge)
  exact ⟨θ,he,by rwa [of_selected h ⟨_,_,H⟩]⟩

theorem equation_at {N : ℕ} {a b r c : ℚ} {s : ℝ} (h : Root N n a b r c s) :
    equationAt N n a b r := by
  dsimp only [equationAt]
  rw [← h.input]
  exact ⟨degree_eq h.index h.cap h.branch,h.poly,h.cap_degree⟩

theorem row_ok {L M R : ℕ} (hn : 1 ≤ n) (hL : 66822 ≤ L) (hM : L < M)
    (lo : 0 < errorAt n 1 L)
    (mid : switchBetween n second.ell (↑(M-1):ℝ))
    (hi : switchBetween (n+1) 1 R) : row n L M R := by
  have hl : (66822:ℝ) ≤ L := by exact_mod_cast hL
  have hm : (66822:ℝ) ≤ ↑(M-1) := by exact_mod_cast (by omega : 66822 ≤ M-1)
  have he : (↑(M-1):ℝ)+1 = M := by rw [Nat.cast_sub (by omega),Nat.cast_one];ring
  obtain ⟨ha,hb⟩ := mid
  rw [he] at hb
  have f := (error_strict hn ell_pos.le).monotoneOn
  constructor
  · intro N h₁ h₂
    have hN := hL.trans h₁
    have hg : (66822:ℝ) ≤ N := by exact_mod_cast hN
    have hd := full hn hg (lo.le.trans
        ((error_strict hn zero_le_one).monotoneOn hl hg (by exact_mod_cast h₁)))
      ((f hg hm (by exact_mod_cast (by omega : N ≤ M-1))).trans ha.le)
    obtain ⟨m,a,b,r,c,s,H,hu⟩ := from_drive hN hd
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hu rfl
    exact ⟨hd,equation_at H⟩
  intro N h₁ h₂
  have hN := hL.trans (hM.le.trans h₁)
  have hg : (66822:ℝ) ≤ N := by exact_mod_cast hN
  have hM' : (66822:ℝ) ≤ M := by exact_mod_cast hL.trans hM.le
  have hR : (66822:ℝ) ≤ R := by exact_mod_cast hN.trans h₂
  have hx := partial_drive hn hg (hb.trans_le (f hM' hg (by exact_mod_cast h₁)))
    (((error_strict (by omega : 1 ≤ n+1) zero_le_one).monotoneOn hg hR
      (by exact_mod_cast h₂)).trans_lt hi.1)
  refine ⟨hx,?_⟩
  obtain ⟨θ,hθ,hd⟩ := hx
  obtain ⟨m,a,b,r,c,s,H,_⟩ := from_drive hN hd
  have he : cOf N = (c:ℝ) := by simp [H.input,cOf]
  have hz := (drive_cross hd (large hg).1).quadratic
  rw [he] at hz
  have hs : second.S (dim N) θ (n+1) < second.σ :=
    (hd.drop n).2.2.trans_le (hd.drop n).2.1
  obtain ⟨hl,hu⟩ := partner_bounds hg hd
  have ht : (N:ℝ) ≤ 500000*second.ell^n := by
    rw [pow_succ] at hu
    linarith only [hu,mul_le_mul_of_nonneg_left
      (show second.ell ≤ 5 by rw [ell_value];norm_num) (pow_pos ell_pos n).le]
  rw [← H.input]
  exact equation_at (s:=second.S (dim N) θ (n+1)) (c:=c)
    ⟨hN,H.input,H.cap,hn,Or.inr ⟨rfl,rfl,rfl⟩,
      ⟨(pow_le_pow_right₀ ell_gt.le (Nat.le_succ n)).trans hl,ht⟩,
      H.rate,hs,hz,shifted hd he rfl hθ.2.ne⟩

end Sumsets.Spectra.IntegerFamily.Intervals
