module

public import SpectrumTruncate

/-! The replacement raises heights and lowers total cost. At the selected row it cannot overshoot the requested visit. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ} {m n : ℤ}

namespace Orbit
open Data
variable (A : Orbit D d)

@[expose] def covers (j : ℝ) (n : ℤ) (P : Entry) : Prop :=
  P.p = A.time n ∧ P.J ≤ A.lengthAt n ∧ (∀ i ∈ D.I, A.heightAt i n ≤ P.V i) ∧
    P.V j ≤ max (D.a j) (A.heightAt j n)

variable {P : Entry}

theorem floor_of (h : A.covers j n P) : P.floors D := by
  intro i hi
  rw [h.1]
  exact (mul_le_mul_of_nonneg_right (A.low hi _) (A.positive _).le).trans (h.2.2.1 i hi)

theorem start_cover (hj : j ∈ D.I) (he : A.endAt (n-1) ≤ cut D j) :
    A.covers j n (beginAt D (A.reset n) (A.time n)) := by
  have hr := A.reset_end (n-1)
  rw [sub_add_cancel] at hr
  refine ⟨rfl,A.replacement _,fun _ hi => A.raised hi _,?_⟩
  exact le_max_of_le_left ((mul_le_mul_of_nonneg_left (hr.trans he) (mp hj).le).trans_eq
    (cut_eq hj))

theorem retain (hj : j ∈ D.I) (h : A.covers j n P) (hc : cut D j ≤ A.endAt n) :
    ∃ R, Step D d (cut D j) P R ∧ A.covers j (n+1) R := by
  let R : Entry := ⟨A.time (n+1),P.J+A.endAt n-P.p,fun i => max (P.V i) (A.endAt n-i*P.p)⟩
  refine ⟨R,⟨_,h.1.symm ▸ A.positive n,hc,?_,?_,A.end_start n,A.floor_of h,?_,rfl,fun _ _ => rfl⟩,
    rfl,?_,?_,?_⟩
  · rw [h.1]
    exact mul_le_mul_of_nonneg_right (A.growth_le n) (A.positive _).le
  · rw [h.1]
    exact mul_le_mul_of_nonneg_right (A.cap n) (A.positive _).le
  · have h₁ := h.2.1
    rw [h.1,endAt]
    rw [lengthAt] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_right (A.budget n) (A.positive n).le]
  · change P.J + A.endAt n - P.p ≤ _
    rw [h.1,endAt,A.next_length]
    linarith only [h.2.1]
  · intro i hi
    change _ ≤ max (P.V i) (A.endAt n-i*P.p)
    rw [A.next_height hi,h.1,endAt,sub_mul]
    exact max_le_max (h.2.2.1 i hi) le_rfl
  change max (P.V j) (A.endAt n-j*P.p) ≤ _
  rw [A.next_height hj,h.1,endAt,sub_mul,← max_assoc]
  exact max_le_max h.2.2.2 le_rfl

theorem portion (hj : j ∈ D.I) (h : A.covers j n P) (hc : cut D j ≤ A.endAt n) (k : ℕ) :
    ∃ R, Chain D d (cut D j) k P R ∧ A.covers j (n+k) R := by
  induction k with
  | zero => exact ⟨P,Chain.nil _,by simpa⟩
  | succ k ih =>
    obtain ⟨Q,hq,hq'⟩ := ih
    obtain ⟨R,hr,hr'⟩ := A.retain hj hq' (hc.trans (A.ordered (by omega)))
    rw [Nat.cast_succ,← add_assoc]
    exact ⟨R,hq.snoc hr,hr'⟩

end Orbit
end Sumsets.Spectra.Many
