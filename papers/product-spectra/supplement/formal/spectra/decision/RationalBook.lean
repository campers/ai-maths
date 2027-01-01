module

public import RationalCases
public import SpectrumEndpoints
public import SpectrumBounded

/-! Rational input and the endpoint conditions of Proposition 5. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Many

structure Book where
  W : ℚ
  I : List ℚ
  a : ℚ → ℚ
  x : ℚ

namespace Book

def M (B : Book) (i : ℚ) := (B.W-i)/B.W

def cut (B : Book) (i : ℚ) := B.a i / B.M i

def growth (B : Book) := B.x/(1-B.a B.x)

def price (x a t : ℚ) := a*(t-1)/(t-x-a)

def base (B : Book) := price B.x (B.a B.x) B.W

def permit (B : Book) (d t : ℚ) : Bool :=
  decide (t ≤ B.W) && B.I.all fun i =>
    decide (0 < B.a i → B.a i * t ≤ t-i ∧ d ≤ (2-price i (B.a i) t)/(1+t))

def endpoints (B : Book) (d : ℚ) : Bool :=
  B.permit d B.W && B.I.all fun i => decide (B.a i ≠ 0) || B.permit d i

end Book

structure Matches (B : Book) (D : Data) : Prop where
  width : (B.W : ℝ) = D.W
  first : (B.x : ℝ) = D.x
  start : B.x ∈ B.I
  mem : ∀ i ∈ B.I, (i : ℝ) ∈ D.I
  image : ∀ i ∈ D.I, ∃ j ∈ B.I, (j : ℝ) = i
  value : ∀ i ∈ B.I, (B.a i : ℝ) = D.a i

namespace Matches

variable {B : Book} {D : Data} (h : Matches B D)

include h

theorem M (i : ℚ) : (B.M i : ℝ) = D.M i := by
  simp [Book.M,Data.M,h.width]

theorem cut {i : ℚ} (hi : i ∈ B.I) : (B.cut i : ℝ) = Many.cut D i := by
  simp [Book.cut,Many.cut,h.value i hi,h.M]

theorem growth : (B.growth : ℝ) = D.growth := by
  simp [Book.growth,Data.growth,h.value _ h.start,h.first]

theorem base : (B.base : ℝ) = D.base := by
  simp [Book.base,Book.price,Data.base,cost,h.value _ h.start,h.first,h.width]

theorem rows {p : ℝ → Prop} :
    (∀ i ∈ B.I, p i) ↔ ∀ j ∈ D.I, p j := by
  refine ⟨fun H j hj => ?_,fun H i hi => H _ (h.mem _ hi)⟩
  obtain ⟨i,hi,rfl⟩ := h.image _ hj
  exact H i hi

theorem some_row {p : ℝ → Prop} :
    (∃ i ∈ B.I, p i) ↔ ∃ j ∈ D.I, p j := by
  refine ⟨fun ⟨i,hi,hp⟩ => ⟨_,h.mem _ hi,hp⟩,?_⟩
  rintro ⟨j,hj,hp⟩
  obtain ⟨i,hi,rfl⟩ := h.image _ hj
  exact ⟨i,hi,hp⟩

theorem positive {i : ℚ} (hi : i ∈ B.I) : 0 < B.a i ↔ 0 < D.a i := by
  rw [← h.value i hi]
  norm_cast

theorem permit (d t : ℚ) : B.permit d t ↔ Permit D d t := by
  simp only [Book.permit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Permit]
  rw [← h.rows]
  refine and_congr ?_ (forall_congr' fun i => forall_congr' fun hi => ?_)
  · rw [← h.width]; norm_cast
  · rw [← h.value i hi]
    unfold Book.price Spectra.value cost
    norm_cast

theorem endpoints (d : ℚ) : B.endpoints d ↔ Endpoints D d := by
  simp only [Book.endpoints,Bool.and_eq_true,h.permit,List.all_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,ne_eq,Endpoints]
  rw [h.width,← h.rows]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [← h.value i hi,← imp_iff_not_or]
  norm_cast

end Matches

end Sumsets.Spectra.Decide
