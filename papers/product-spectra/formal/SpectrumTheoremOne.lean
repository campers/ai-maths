module

public import SpectrumUniversalTest
public import SpectrumRational
public import SpectrumAllDegrees

/-! Theorem 1 for arbitrary finite data. At most two prescribed arguments give rational dimensions for rational data. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Finite
open Sumsets.Spectra.Many


open Alg

variable {W x y : ℝ} {a : ℝ → ℝ}

theorem from_fraction {E : Set ℝ} (h : ∃ d : ℚ, 0 < d ∧ dimH E = ENNReal.ofReal d) :
    Rational (dimH E).toReal := by
  obtain ⟨d,hd,he⟩ := h
  rw [he,ENNReal.toReal_ofReal (by exact_mod_cast hd.le)]
  exact ⟨d,rfl⟩

theorem single (hw : Rational W) (hx : x ∈ Ico 1 W ∧ Rational x ∧ Rational (a x))
    (he : (levels W {x} a).Nonempty) : Rational (dimH (levels W {x} a)).toReal := by
  have eq : levels W {x} a = one W x (a x) := by ext; simp [levels,one]
  rw [eq] at he ⊢
  obtain ⟨w,rfl⟩ := hw
  obtain ⟨⟨hl,hu⟩,⟨u,rfl⟩,⟨r,hr⟩⟩ := hx
  rw [← hr] at he ⊢
  exact from_fraction (rational_one w u r (by exact_mod_cast hl) (by exact_mod_cast hu) he)

theorem double (hw : Rational W) (h : x < y)
    (hx : x ∈ Ico 1 W ∧ Rational x ∧ Rational (a x))
    (hy : y ∈ Ico 1 W ∧ Rational y ∧ Rational (a y))
    (he : (levels W {x,y} a).Nonempty) :
    Rational (dimH (levels W {x,y} a)).toReal := by
  have eq : levels W {x,y} a = two W x y (a x) (a y) := by ext; simp [levels,two]
  rw [eq] at he ⊢
  obtain ⟨w,rfl⟩ := hw
  obtain ⟨⟨hl,_⟩,⟨u,rfl⟩,⟨r,hr⟩⟩ := hx
  obtain ⟨⟨_,hu⟩,⟨v,rfl⟩,⟨s,hs⟩⟩ := hy
  rw [← hr,← hs] at he ⊢
  exact from_fraction (Duo.pair_rational w u v r s
    (by exact_mod_cast hl) (by exact_mod_cast h) (by exact_mod_cast hu) he)

theorem small : Small := by
  intro W hw hW I a hf hn hi he
  rcases (show I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2 by omega) with h|h|h
  · have h₀ := (ncard_eq_zero hf).mp h
    have hs := zero_size (S:=I) hw fun i h => (hi i h).1.1
    rw [zero_set (a:=a) (by simp [h₀]),hs.2.1,ENNReal.toReal_ofReal hs.1.le]
    exact Rational.two.div (Rational.one.add hW)
  · obtain ⟨x,rfl⟩ := ncard_eq_one.mp h
    exact single hW (hi x (by simp)) he
  obtain ⟨x,y,hne,rfl⟩ := ncard_eq_two.mp h
  have hx := hi x (by simp)
  have hy := hi y (by simp)
  rcases hne.lt_or_gt with hl|hl
  · exact double hW hl hx hy he
  rw [Set.pair_comm x y] at he ⊢
  exact double hW hl hy hx he

theorem theorem_one : TheoremOne :=
  ⟨criterion,algebraic_dimension,small,AllDegrees.every_degree⟩

end Sumsets.Spectra.Finite
