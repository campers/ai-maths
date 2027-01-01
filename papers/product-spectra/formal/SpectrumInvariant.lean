module

public import SpectrumVisitLimits

/-! Heights in a bilateral limit obey the ordinary cap and the sharp comparison of two rows. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ} {m n : ℤ}

namespace Orbit
open Data
variable (A : Orbit D d)

theorem growth_le (n : ℤ) : D.growth ≤ A.T n :=
  Data.grows (A.main n) (A.range n).2.1
theorem tall (n : ℤ) : 1 < A.T n := D.gt.trans_le (A.growth_le n)
theorem long (n : ℤ) : 1 < A.L n := (A.tall n).trans_le (A.range n).2.1
theorem tp (n : ℤ) : 0 < A.T n := zero_lt_one.trans (A.tall n)
theorem lp (n : ℤ) : 0 < A.L n := zero_lt_one.trans (A.long n)
theorem cap (n : ℤ) : A.T n ≤ D.W := (A.range n).2.2
theorem length (n : ℤ) : A.T n ≤ A.L n := (A.range n).2.1
theorem nn (n : ℤ) : 0 ≤ A.S n := (A.cost n).1.1
theorem low (hi : i ∈ D.I) (n : ℤ) : D.a i ≤ A.U i n := (A.scores i hi n).1.1
theorem up (hi : i ∈ D.I) (n : ℤ) : A.U i n ≤ 1 := (A.scores i hi n).1.2
theorem nonneg (hi : i ∈ D.I) (n : ℤ) : 0 ≤ A.U i n := (ann hi).trans (A.low hi n)
theorem last (hi : i ∈ D.I) (n : ℤ) : A.T n-i ≤ A.U i (n+1)*A.L n :=
  (le_max_right _ _).trans_eq (A.scores i hi n).2.symm
theorem prior (hi : i ∈ D.I) (n : ℤ) : A.U i n ≤ A.U i (n+1)*A.L n :=
  (le_max_left _ _).trans_eq (A.scores i hi n).2.symm

/-- A bounded excess which contracts from the infinite past must be nonpositive. -/
theorem invariant (Z : ℤ → ℝ) (b : ℝ) (hb : ∀ n, Z n ≤ b)
    (h : ∀ n, Z (n+1)*A.L n ≤ max (Z n) 0) (m : ℤ) : Z m ≤ 0 := by
  by_contra! hp
  let c := sSup (Set.range Z)
  have hs : BddAbove (Set.range Z) := ⟨b,by rintro _ ⟨n,rfl⟩;exact hb n⟩
  have hu (n) : Z n ≤ c := le_csSup hs (mem_range_self n)
  have hc := hp.trans_le (hu _)
  have hg := zero_lt_one.trans D.gt
  suffices c ≤ c/D.growth by
    linarith only [(le_div_iff₀ hg).mp this,mul_lt_mul_of_pos_left D.gt hc]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨n,rfl⟩
  rcases le_total (Z n) 0 with hn|hn
  · exact hn.trans (div_pos hc hg).le
  have he := (h (n-1)).trans (max_le (hu _) hc.le)
  rw [sub_add_cancel] at he
  exact (le_div_iff₀ hg).mpr ((mul_le_mul_of_nonneg_left
    ((A.growth_le _).trans (A.length _)) hn).trans he)

theorem height_end (hi : i ∈ D.I) (n : ℤ) : A.T n-i ≤ D.M i*A.T n := by
  apply le_of_mul_le_mul_left _ D.wp
  rw [← mul_assoc,D.id_m]
  linarith only [mul_le_mul_of_nonneg_left (A.cap n) (pos hi).le]

theorem height (hi : i ∈ D.I) (m : ℤ) : A.U i m ≤ D.M i := by
  apply sub_nonpos.mp
  apply A.invariant (fun n => A.U i n-D.M i) 1
    (fun n => sub_le_self _ (mp hi).le |>.trans (A.up hi n)) _ m
  intro n
  rw [sub_mul,(A.scores i hi n).2,sub_le_iff_le_add]
  apply max_le
  · linarith only [le_max_left (A.U i n-D.M i) 0,
      mul_le_mul_of_nonneg_left (A.long n).le (mp hi).le]
  linarith only [le_max_right (A.U i n-D.M i) 0,A.height_end hi n,
    mul_le_mul_of_nonneg_left (A.length n) (mp hi).le]

theorem compare (hi : i ∈ D.I) (m : ℤ) : A.U i m*D.M D.x ≤ A.U D.x m*D.M i := by
  apply sub_nonpos.mp
  apply A.invariant (fun n => A.U i n*D.M D.x-A.U D.x n*D.M i) (D.M D.x)
    (fun n => (sub_le_self _ (mul_nonneg (A.nonneg D.mem n) (mp hi).le)).trans
      (mul_le_of_le_one_left (mp D.mem).le (A.up hi n))) _ m
  intro n
  have hh : (A.T n-i)*D.M D.x ≤ (A.T n-D.x)*D.M i := by
    apply le_of_mul_le_mul_right _ D.wp
    rw [mul_assoc,mul_assoc,mul_comm _ D.W,mul_comm (D.M i) D.W,D.id_m,D.id_m]
    linarith only [mul_nonneg (sub_nonneg.mpr (left hi)) (sub_nonneg.mpr (A.cap n))]
  rw [sub_mul,mul_right_comm,mul_right_comm (A.U D.x _),(A.scores i hi n).2,
    sub_le_iff_le_add,max_mul_of_nonneg _ _ (mp D.mem).le]
  apply max_le
  · linarith only [le_max_left (A.U i n*D.M D.x-A.U D.x n*D.M i) 0,
      mul_le_mul_of_nonneg_right (A.prior D.mem n) (mp hi).le]
  linarith only [le_max_right (A.U i n*D.M D.x-A.U D.x n*D.M i) 0,hh,
    mul_le_mul_of_nonneg_right (A.last D.mem n) (mp hi).le]

end Orbit
end Sumsets.Spectra.Many
