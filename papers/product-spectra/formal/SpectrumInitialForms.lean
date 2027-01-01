module

public import SpectrumBranchHeight

/-! Uniform estimates for the two coefficients in the relation between powers. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

section
variable {F : Type*} [Field F]

/-- The initial two scalar values, written over the small field. -/
@[expose] def initial (a b s : F) := b*s-2*a
@[expose] def following (a b z s : F) := ((z-15)*a+(z+1)*b)*s-2*(b-a)

@[expose] def coef (a b z s y : F) := following a b z s - y * initial a b s

end

variable {a b : K}

theorem firstH (ha : logHeight₁ a ≤ 10*wt K) (hb : logHeight₁ b ≤ 11*wt K) (s : K) :
    logHeight₁ (initial a b s) ≤ 23*wt K + logHeight₁ s := by
  rw [initial]
  grw [subH,logHeight₁_mul_le,logHeight₁_mul_le]
  have hc := bits K 2 1 (by norm_num) (by norm_num)
  norm_num at hc
  linarith only [ha,hb,hc]

theorem secondH (ha : logHeight₁ a ≤ 10*wt K) (hb : logHeight₁ b ≤ 11*wt K) (z s : K) :
    logHeight₁ (following a b z s) ≤ 52*wt K + 2*logHeight₁ z + logHeight₁ s := by
  rw [following]
  grw [subH,logHeight₁_mul_le,addH,logHeight₁_mul_le,logHeight₁_mul_le,logHeight₁_mul_le,
    subH,addH,subH,logHeight₁_one]
  have hc := bits K 2 1 (by norm_num) (by norm_num)
  have hd := bits K 15 4 (by norm_num) (by norm_num)
  norm_num at hc hd
  linarith only [ha,hb,hc,hd]

theorem coefH (ha : logHeight₁ a ≤ 10*wt K) (hb : logHeight₁ b ≤ 11*wt K) (z s y : K) :
    logHeight₁ (coef a b z s y) ≤
      76*wt K + 2*logHeight₁ z + 2*logHeight₁ s + logHeight₁ y := by
  rw [coef]
  grw [subH,logHeight₁_mul_le]
  linarith only [firstH ha hb s,secondH ha hb z s]

end Sumsets.Spectra.IntegerFamily
