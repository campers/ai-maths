module

public import SieveGrids
public import ProductDivisors

/-! Counting integer products by their determinant with one reduced slope. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

theorem count_image {α γ : Type} {A : Set α} {N : ℝ} (h : Count A N) (f : α → γ) :
    Count (f '' A) N := by
  classical
  obtain ⟨s,hs,hn⟩ := h
  refine ⟨s.image f,?_, (Nat.cast_le.mpr Finset.card_image_le).trans hn⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Finset.mem_image.mpr ⟨x,hs hx,rfl⟩

@[expose] def Slice (q : ℚ) (X : ℝ) (j : ℤ) : Set (ℤ × ℤ) :=
  {w | |(w.2 : ℝ)| ≤ X ∧ w.1*q.den-w.2*q.num=j}

/-- Once the signed determinant is fixed, the second coordinate lies in one
residue class. The first is then determined. -/
theorem slice_count {X : ℝ} (hx : 0 < X) (q : ℚ) (j : ℤ) :
    Count (Slice q X j) (1+2*X/q.den) := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rcases (Slice q X j).eq_empty_or_nonempty with he|⟨⟨u,v⟩,_,he⟩
  · rw [he]
    exact Count.empty (by positivity)
  change u*q.den-v*q.num=j at he
  have hh := grid_count (p := 1) (by norm_num) (-(v:ℝ)/q.den) (div_nonneg hx.le hd.le)
  rw [Nat.cast_one,mul_one,← mul_div_assoc] at hh
  refine (count_image hh (fun k => (u+k*q.num,v+k*q.den))).restrict ?_
  rintro ⟨a,b⟩ ⟨hb,h⟩
  change a*q.den-b*q.num=j at h
  change |(b:ℝ)| ≤ X at hb
  have h₁ : (a-u)*q.den = q.num*(b-v) := by linarith only [h,he]
  have h₂ : (q.den:ℤ) ∣ q.num*(b-v) := ⟨a-u, h₁.symm.trans (mul_comm _ _)⟩
  have h₃ : (q.den:ℤ) ∣ b-v := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    apply q.reduced.symm.dvd_of_dvd_mul_left
    rw [← Int.natAbs_mul]
    simpa using Int.natAbs_dvd_natAbs.mpr h₂
  obtain ⟨k,hk⟩ := h₃
  have ha : a-u = k*q.num := by
    have hp : (q.den:ℤ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    apply mul_right_cancel₀ hp
    rw [h₁,hk]
    ring
  refine ⟨k,?_,Prod.ext (by dsimp; linarith) (by dsimp; linarith)⟩
  change |(k:ℝ)/(↑(1:ℕ):ℝ) - -(v:ℝ)/q.den| ≤ _
  rw [Nat.cast_one,div_one,show (k:ℝ) - -(v:ℝ)/q.den = (b:ℝ)/q.den by
    have h' : (b:ℝ)-v=q.den*(k:ℝ) := by exact_mod_cast hk
    field_simp
    linarith only [h'],abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right hb hd.le

@[expose] def Strip (z X E : ℝ) : Set (ℤ × ℤ) :=
  {w | w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ |(w.1:ℝ)| ≤ X ∧ |(w.2:ℝ)| ≤ X ∧
    |z-(w.1:ℝ)/w.2| ≤ E}

theorem det_bound {z X E : ℝ} {w : ℤ × ℤ} (hw : w ∈ Strip z X E) {q : ℚ}
    (hq : |z-(q:ℝ)| ≤ E) :
    |((w.1*q.den-w.2*q.num : ℤ):ℝ)| ≤ 2*X*q.den*E := by
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hv : (w.2:ℝ) ≠ 0 := by exact_mod_cast hw.2.1
  have h : |(w.1:ℝ)/w.2 - (q:ℝ)| ≤ E+E := by
    refine (abs_sub_le _ z _).trans (add_le_add ?_ hq)
    rw [abs_sub_comm]
    exact hw.2.2.2.2
  have he : 0 ≤ E := (abs_nonneg _).trans hq
  push_cast
  rw [show (w.1:ℝ)*q.den-(w.2:ℝ)*q.num =
    ((w.1:ℝ)/w.2-(q:ℝ)) * w.2 * q.den by rw [Rat.cast_def]; field_simp,
    abs_mul,abs_mul,abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h hw.2.2.2.1 (abs_nonneg _)
    (add_nonneg he he)) hd.le).trans_eq (by ring)

theorem strip_count {z X E : ℝ} (hx : 0 < X) {q : ℚ}
    (hq : |z-(q:ℝ)| ≤ E) (hd : (q.den:ℝ) ≤ X) :
    Count (Strip z X E) (3*X/q.den+12*X^2*E) := by
  have h₁ : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have he : 0 ≤ E := (abs_nonneg _).trans hq
  have h := grid_count (p := 1) (by norm_num) 0
    (by positivity : 0 ≤ 2*X*q.den*E)
  simp only [Nat.cast_one,mul_one] at h
  have hh := h.bundle (G := Slice q X) (by positivity : 0 ≤ 1+2*X/q.den)
    (fun j _ => slice_count hx _ j)
  refine (hh.up ?_).restrict ?_
  · have h' : 1+2*X/q.den ≤ 3*X/q.den := by field_simp; linarith
    refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 1+2*(2*X*q.den*E))).trans_eq ?_
    field_simp
    ring
  · intro w hw
    refine mem_iUnion₂.mpr ⟨w.1*q.den-w.2*q.num,?_,hw.2.2.2.1,rfl⟩
    simpa [Grid] using det_bound hw hq

/-- Candidates retain both integer coordinates, including repeated fractions. -/
abbrev Candidate := ℕ × ℤ

@[expose] def Lifts (w : ℤ × ℤ) : Set Candidate :=
  {i | ∃ (a : ℤ) (b : ℕ), w.1=i.1*a ∧ w.2=i.2*b}

theorem lifts_count {z X E A : ℝ} {w : ℤ × ℤ} (hw : w ∈ Strip z X E)
    (hA : 0 ≤ A) (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X → (n.divisors.card:ℝ) ≤ A) :
    Count (Lifts w) (A^2) := by
  let f := w.1.natAbs.divisors ×ˢ w.2.natAbs.divisors
  have h : Count (↑f : Set (ℕ × ℕ)) (A^2) := by
    refine ⟨f,Subset.rfl,?_⟩
    unfold f
    rw [Finset.card_product,Nat.cast_mul,pow_two]
    exact mul_le_mul (ht _ (Int.natAbs_pos.mpr hw.1) (by
      simpa only [Nat.cast_natAbs,Int.cast_abs] using hw.2.2.1))
      (ht _ (Int.natAbs_pos.mpr hw.2.1) (by
      simpa only [Nat.cast_natAbs,Int.cast_abs] using hw.2.2.2.1)) (by positivity) hA
  refine (count_image h (fun x => (x.1,w.2/(x.2:ℤ)))).restrict ?_
  rintro ⟨p,m⟩ ⟨a,b,h₁,h₂⟩
  change w.1 = p*a at h₁
  change w.2 = m*b at h₂
  have hh : (b:ℤ) ≠ 0 := by
    intro hb
    apply hw.2.1
    rw [h₂,hb,mul_zero]
  refine ⟨(p,b),Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,(Int.natAbs_pos.mpr hw.1).ne'⟩,
    Nat.mem_divisors.mpr ⟨?_,(Int.natAbs_pos.mpr hw.2.1).ne'⟩⟩,Prod.ext rfl ?_⟩
  · rw [h₁,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  · rw [h₂,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_left _ _
  · exact (Int.ediv_eq_iff_eq_mul_left hh ⟨m,h₂.trans (mul_comm _ _)⟩).mpr h₂

theorem slope_count {z X E A D : ℝ} (hx : 0 < X) (hA : 0 ≤ A) (hd : 0 < D) (he : 0 ≤ E)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X → (n.divisors.card:ℝ) ≤ A)
    (hmin : ∀ q : ℚ, |z-(q:ℝ)| ≤ E → D ≤ q.den) :
    Count (⋃ w ∈ Strip z X E, Lifts w) ((3*X/D+12*X^2*E)*A^2) := by
  rcases (Strip z X E).eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
    exact Count.empty (by positivity)
  let q := Rat.divInt w.1 w.2
  have hq : |z-(q:ℝ)| ≤ E := by simpa only [q,Rat.cast_divInt] using hw.2.2.2.2
  have h₁ : (q.den:ℝ) ≤ X := by
    have hg : q.den ∣ w.2.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd w.1 w.2)
    refine le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hw.2.1) hg)) ?_
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hw.2.2.2.1
  have hs := (strip_count hx hq h₁).up (add_le_add_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*X) hd (hmin q hq)) (12*X^2*E))
  exact hs.bundle (by positivity) (fun _ hw => lifts_count hw hA ht)

end Sumsets.MulGrid
