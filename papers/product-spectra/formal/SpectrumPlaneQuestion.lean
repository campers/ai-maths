module

public import SpectrumDistributionQuestion

/-! Integral forms for the unknown z and parameter t=N−6 in the specialisation theorem. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Uniform treatment of the two columns over any commutative ring. -/
@[expose] def grow (a b z : R) : ℕ → R × R
  | 0 => (a,b)
  | i+1 =>
    let (g,j) := grow a b z i
    (j-g,(z-15)*g+(z+1)*j)

@[expose] def coeff₀ (z g j : R) := (15-z)*g^2-2*(z-3)*g*j
@[expose] def coeff₁ (z g j r : R) := 2*r*((15-z)*g-(z-3)*j)+4*11*j*(j-g)
@[expose] def coeff₂ (z j r : R) := r*((15-z)*r-4*11*j)
@[expose] def offset (m : ℕ) : R := 4*16^m*7452

/-- Clear t on the full branch. -/
@[expose] def line (z t g j : R) := coeff₀ z g j*t + 144*j*(j-g)

/-- Clear (11t)² on the transition. -/
@[expose] def conic (z t g j r : R) :=
  11^2*coeff₀ z g j*t^2 + 36*11*coeff₁ z g j r*t + 36^2*coeff₂ z j r

@[expose] def pol (second : Bool) (m : ℕ) (z t : R) : R :=
  if second then
    conic z t (grow 1 8 z m).1 (grow 1 8 z m).2 (offset m)
  else
    line z t (grow 587 1276 z m).1 (grow 587 1276 z m).2

@[expose] def family (second : Bool) (m : ℕ) : Plane :=
  pol second m (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Generic irreducibility in the coordinate convention of Theorem 1.2. -/
@[expose] def Generic : Prop :=
  ∀ b : Bool, ∀ n : ℕ, 2 ≤ n → 0 < deg (family b n) ∧ Irreducible (generic (family b n))

end Sumsets.Spectra.IntegerFamily.Distribution
