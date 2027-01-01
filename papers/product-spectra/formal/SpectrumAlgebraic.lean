module

public import SpectrumPersistence

/-! The algebraic dimension assertion of Theorem 1. The first nonzero condition forces the least one to be positive. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {W : ℝ} {I : Set ℝ} {a : ℝ → ℝ}

theorem alternatives (hf : I.Finite) (hi : ∀ i ∈ I, 1 ≤ i ∧ i < W)
    (he : (levels W I a).Nonempty) :
    (∀ i ∈ I, a i = 0) ∨ ∃ x, First W I a x ∧
      (∀ i ∈ I, i < W ∧ 0 ≤ a i ∧ a i ≤ (W-i)/W) ∧
      ∀ i ∈ I, ∀ j ∈ I, i < j →
        (1-a j)/j ≤ (1-a i)/i ∧ a j/(W-j) ≤ a i/(W-i) := by
  obtain ⟨z,hz,hv⟩ := he
  have hcap (i) (h : i ∈ I) : i < W ∧ 0 ≤ a i ∧ a i ≤ (W-i)/W :=
    ⟨(hi i h).2,((one_value W i (a i) (hi _ h).1 (hi _ h).2).1).mp ⟨z,hz,hv _ h⟩⟩
  have hp (i) (h : i ∈ I) (j) (h' : j ∈ I) (hl : i < j) :
      (1-a j)/j ≤ (1-a i)/i ∧ a j/(W-j) ≤ a i/(W-i) :=
    ((pair_test W i j (a i) (a j) (hi i h).1 hl (hi j h').2).mp
      ⟨z,hz,hv _ h,hv _ h'⟩).2.2.2
  by_cases hpos : ∃ i ∈ I, 0 < a i
  · obtain ⟨j,hj,hj'⟩ := hpos
    obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_min_image id ⟨j,hf.mem_toFinset.mpr hj⟩
    have h₀ := hf.mem_toFinset.mp hx
    have hmin (i) (h : i ∈ I) : x ≤ i := hm _ (hf.mem_toFinset.mpr h)
    have ha : 0 < a x := by
      rcases (hmin j hj).eq_or_lt with h|h
      · rwa [h]
      have he := (div_pos hj' (sub_pos.mpr (hcap _ hj).1)).trans_le (hp x h₀ j hj h).2
      rwa [lt_div_iff₀ (sub_pos.mpr (hcap _ h₀).1),zero_mul] at he
    exact .inr ⟨x,⟨h₀,(hi _ h₀).1,(hcap _ h₀).1,ha,hmin⟩,hcap,hp⟩
  exact .inl fun i h =>
    le_antisymm (le_of_not_gt (fun hh => hpos ⟨i,h,hh⟩)) (hcap i h).2.1

theorem zero_set (hz : ∀ i ∈ I, a i = 0) : levels W I a = levels W I (fun _ => 0) := by
  ext y
  exact and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun h => by rw [hz i h]

theorem algebraic_dimension : AlgebraicDimension := by
  intro W hw hW I a hf hi he
  rcases alternatives hf (fun i h => ⟨(hi i h).1,(hi i h).2.1⟩) he with h|⟨x,h,hcap,hp⟩
  case inr =>
    let D : Data := ⟨W,I,a,x,hf,h,hcap,hp⟩
    exact algebraic (D:=D) ⟨hW,fun i h => (hi i h).2.2⟩ he
  have hs := zero_size (S:=I) hw fun i h => (hi i h).1
  rw [zero_set h,hs.2.1,ENNReal.toReal_ofReal hs.1.le]
  obtain ⟨q,hq⟩ := Rational.two.div (Rational.one.add hW)
  rw [← hq]
  exact isAlgebraic_ratCast ℚ q

end Sumsets.Spectra.Alg
