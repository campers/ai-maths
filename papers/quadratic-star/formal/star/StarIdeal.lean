module

public import StarCurves
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.DualNumber

@[expose] public section
noncomputable section
namespace StarExample
open MvPolynomial

/-- x is the first endpoint, v the scaled displacement, u the scale. -/
inductive Index where
  | base : Coord → Index
  | vel : Coord → Index
  | scale

abbrev F (k : Type*) [CommRing k] := MvPolynomial Index k

section
variable {R : Type*} [CommRing R]

def quartic (x v : Pt R) : R :=
  (x .a * v .c + x .c * v .a) * v .b * v .d * v .e

def topWord (v : Pt R) : R := v .a * v .b * v .c * v .d * v .e

theorem On.ace {x : Pt R} (h : On x) : x .a * x .c * x .e = 0 := by
  have f := h .ae
  have g := h .cz
  simp only [eqs] at f g
  linear_combination x .c * f + x .t * g

theorem On.bde {x : Pt R} (h : On x) : x .b * x .d * x .e = 0 :=
  h.rev.ace

private theorem split_zero {x y : Pt R} (hx : On x) (hy : On y) :
    x .a * x .c * (y .b - x .b) * (y .d - x .d) * (y .e - x .e) = 0 := by
  have f := hx .ab
  have g := hx .cd
  simp only [eqs] at f g
  linear_combination
    x .a * x .c * hy.bde - y .b * y .d * hx.ace -
    x .c * (y .d - x .d) * (y .e - x .e) * f -
    x .a * y .b * (y .e - x .e) * g

/-- The true endpoint relation over arbitrary commutative coefficient rings. -/
theorem endpoint_relation {x v : Pt R} {u : R} (hx : On x) (hy : On (shift x v u)) :
    u^4 * (quartic x v + u * topWord v) = 0 := by
  have h := split_zero hx hy
  have g := split_zero hy hx
  simp only [shift] at h g
  unfold quartic topWord
  linear_combination -g - h

end

section Presentation
variable (k : Type*) [CommRing k]

def base : Pt (F k) := fun i => X (.base i)
def vel : Pt (F k) := fun i => X (.vel i)
def scale : F k := X .scale

/-- These two lists impose the equations at x and x+uv. -/
def endpoints : Ideal (F k) :=
  Ideal.span (Set.range (eqs (base k)) ∪
    Set.range (eqs (shift (base k) (vel k) (scale k))))

/-- The symmetric presentation, with u specialized to zero. -/
def symmetric : Ideal (F k) :=
  Ideal.span ({scale k} ∪ Set.range (eqs (base k)) ∪ Set.range (dir (base k) (vel k)))

/-- Contract from the open locus u ≠ 0 and then set u to zero.
The order of these operations matters. -/
def starIdeal : Ideal (F k) :=
  Ideal.span ({scale k} ∪ {f | ∃ n : ℕ, (scale k)^n * f ∈ endpoints k})

def obstruction : F k := quartic (base k) (vel k)

end Presentation

section Maps
variable {k R : Type*} [CommRing k] [CommRing R]

def coords (x v : Pt R) (u : R) : Index → R
  | .base i => x i
  | .vel i => v i
  | .scale => u

def atPt (c : k →+* R) (x v : Pt R) (u : R) : F k →+* R :=
  eval₂Hom c (coords x v u)

@[simp] theorem at_base (c : k →+* R) (x v : Pt R) (u : R) (i : Coord) :
    atPt c x v u (base k i) = x i := by simp [atPt, base, coords]

@[simp] theorem at_vel (c : k →+* R) (x v : Pt R) (u : R) (i : Coord) :
    atPt c x v u (vel k i) = v i := by simp [atPt, vel, coords]

@[simp] theorem at_scale (c : k →+* R) (x v : Pt R) (u : R) :
    atPt c x v u (scale k) = u := by simp [atPt, scale, coords]

theorem map_eqs (g : F k →+* R) (x : Pt (F k)) (i : Rel) :
    g (eqs x i) = eqs (fun j => g (x j)) i := by
  cases i <;> simp only [eqs, map_sub, map_mul]

theorem map_dir (g : F k →+* R) (x v : Pt (F k)) (i : Rel) :
    g (dir x v i) = dir (fun j => g (x j)) (fun j => g (v j)) i := by
  cases i <;> simp only [dir, map_sub, map_mul, map_add]

theorem map_shift (g : F k →+* R) (x v : Pt (F k)) (u : F k) :
    (fun j => g (shift x v u j)) =
      shift (fun j => g (x j)) (fun j => g (v j)) (g u) := by
  funext i
  simp only [shift, map_add, map_mul]

theorem on_iff (g : F k →+* R) :
    endpoints k ≤ RingHom.ker g ↔
    On (fun i => g (base k i)) ∧
    On (shift (fun i => g (base k i)) (fun i => g (vel k i)) (g (scale k))) := by
  simp only [endpoints, Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff,
    SetLike.mem_coe, RingHom.mem_ker, map_eqs, map_shift, On]

theorem tangent_iff (g : F k →+* R) :
    symmetric k ≤ RingHom.ker g ↔
    g (scale k) = 0 ∧ Tangent (fun i => g (base k i)) (fun i => g (vel k i)) := by
  simp only [symmetric, Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_eqs, map_dir, Tangent, On,
    and_assoc]
end Maps

section Comparison
variable {k : Type*} [CommRing k]

theorem scale_mem : scale k ∈ starIdeal k := Ideal.subset_span (Or.inl rfl)

theorem saturate {f : F k} (n : ℕ) (h : scale k ^ n * f ∈ endpoints k) :
    f ∈ starIdeal k := Ideal.subset_span (Or.inr ⟨n,h⟩)

theorem comparison : symmetric k ≤ starIdeal k := by
  have hx (i : Rel) : eqs (base k) i ∈ endpoints k :=
    Ideal.subset_span (Or.inl ⟨i,rfl⟩)
  have hy (i : Rel) : eqs (shift (base k) (vel k) (scale k)) i ∈ endpoints k :=
    Ideal.subset_span (Or.inr ⟨i,rfl⟩)
  rw [symmetric, Ideal.span_le, Set.union_subset_iff, Set.union_subset_iff,
    Set.singleton_subset_iff, Set.range_subset_iff, Set.range_subset_iff]
  refine ⟨⟨scale_mem,fun i => saturate 0 (by simpa using hx i)⟩,fun i => ?_⟩
  have h := (endpoints k).sub_mem (hy i) (hx i)
  rw [expand, add_sub_cancel_left] at h
  have h' := saturate (f := dir (base k) (vel k) i + scale k * eqs (vel k) i)
    1 (by simpa using h)
  simpa using (starIdeal k).sub_mem h' ((starIdeal k).mul_mem_right (eqs (vel k) i) scale_mem)

theorem quartic_mem : obstruction k ∈ starIdeal k := by
  let g := Ideal.Quotient.mk (endpoints k)
  have he : endpoints k ≤ RingHom.ker g :=
    fun _ h => RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨hx,hy⟩ := (on_iff g).mp he
  have h := endpoint_relation hx hy
  have lifted : obstruction k + scale k * topWord (vel k) ∈ starIdeal k := by
    apply saturate 4
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change g _ = 0
    simpa only [obstruction, quartic, topWord, map_mul, map_add, map_pow] using h
  simpa using (starIdeal k).sub_mem lifted
    ((starIdeal k).mul_mem_right (topWord (vel k)) scale_mem)

open Polynomial in
/-- Every homomorphism out of the symmetric presentation into any field
annihilates the contracted ideal. Use polynomials, not just rational points. -/
theorem lift_to_field {K : Type*} [Field K] (g : F k →+* K)
    (hg : symmetric k ≤ RingHom.ker g) : starIdeal k ≤ RingHom.ker g := by
  obtain ⟨hs,h⟩ := (tangent_iff g).mp hg
  obtain ⟨u,p,w,hu,h₀,hp,hq,hx,hv⟩ := all_fibers h
  let c : k →+* K := g.comp MvPolynomial.C
  let s := atPt (Polynomial.C.comp c) p w u
  have he : endpoints k ≤ RingHom.ker s := by
    rw [on_iff]
    simpa only [s, at_base, at_vel, at_scale] using And.intro hp hq
  have split : (evalRingHom (0 : K)).comp s = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (s (MvPolynomial.C r)).eval 0 = _
      simp [s,atPt,c]
    · intro i
      change (s (MvPolynomial.X i)).eval 0 = _
      cases i with
      | base j =>
        change (s (base k j)).eval 0 = g (base k j)
        simpa only [s, at_base] using hx j
      | vel j =>
        change (s (vel k j)).eval 0 = g (vel k j)
        simpa only [s, at_vel] using hv j
      | scale =>
        change (s (scale k)).eval 0 = g (scale k)
        simpa only [s, at_scale, hs] using h₀
  rw [starIdeal, Ideal.span_le, Set.union_subset_iff, Set.singleton_subset_iff]
  refine ⟨RingHom.mem_ker.mpr hs, ?_⟩
  rintro f ⟨n,hn⟩
  have hm : s (scale k ^ n * f) = 0 := he hn
  rw [map_mul, map_pow, show s (scale k) = u from at_scale ..] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left (pow_ne_zero n hu)
  rw [SetLike.mem_coe, RingHom.mem_ker, ← split, RingHom.comp_apply, hz, map_zero]

theorem lift_to_prime (J : Ideal (F k)) [J.IsPrime]
    (hJ : symmetric k ≤ J) : starIdeal k ≤ J := by
  let R := F k ⧸ J
  let g := (algebraMap R (FractionRing R)).comp (Ideal.Quotient.mk J)
  have H : RingHom.ker g = J := by
    ext f
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem (I := J)]
    dsimp only [g,R,RingHom.comp_apply]
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _))
  rw [← H] at hJ ⊢
  exact lift_to_field g hJ

theorem same_radical : (symmetric k).radical = (starIdeal k).radical := by
  refine le_antisymm (Ideal.radical_mono comparison) ?_
  suffices auxiliary : starIdeal k ≤ (symmetric k).radical by
    simpa only [Ideal.radical_idem] using Ideal.radical_mono auxiliary
  rw [Ideal.radical_eq_sInf]
  refine le_sInf (fun J hJ => ?_)
  have : J.IsPrime := hJ.2
  exact lift_to_prime J hJ.1
end Comparison

section Witness
variable {R : Type*} [CommRing R]

theorem Tangent.ace {x v : Pt R} (h : Tangent x v) :
    x .a*x .c*v .e + (x .a*v .c + x .c*v .a)*x .e = 0 := by
  have f := h.2 .ae
  have g := h.2 .cz
  have m := h.1 .ae
  have n := h.1 .cz
  simp only [eqs,dir] at f g m n
  linear_combination x .c * f + v .c * m + x .t * g + v .t * n

private theorem twice_cubic {x v : Pt R} (h : Tangent x v) :
    2 * x .a * x .c * v .b * v .d * v .e = 0 := by
  have α := h.ace
  have β := h.rev.ace
  have g := h.2 .ab
  have j := h.2 .cd
  simp only [flip,pt,dir] at β g j
  linear_combination v .b * v .d * α + v .a * v .c * β +
    (v .e * x .c * v .d - x .e * v .c * v .d) * g -
    (v .e * x .b * v .a + x .e * v .a * v .b) * j

private theorem edge_sq {a b p q : R} (e : a * b = 0) (d : a * q + b * p = 0) :
    (a*q)^2 = 0 := by
  linear_combination a * q * d - p * q * e

theorem Tangent.square {x v : Pt R} (h : Tangent x v) : quartic x v ^ 2 = 0 := by
  have hab := edge_sq (a := x .a) (b := x .b) (p := v .a) (q := v .b) (h.1 .ab) (h.2 .ab)
  have hcd := edge_sq (a := x .c) (b := x .d) (p := v .c) (q := v .d) (h.1 .cd) (h.2 .cd)
  unfold quartic
  linear_combination (v .c * v .d * v .e)^2 * hab +
    (v .a * v .b * v .e)^2 * hcd +
    (v .a * v .b * v .c * v .d * v .e) * twice_cubic h

theorem square_mem : obstruction R ^ 2 ∈ symmetric R := by
  let g := Ideal.Quotient.mk (symmetric R)
  have he : symmetric R ≤ RingHom.ker g :=
    fun _ h => RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change g _ = 0
  simpa only [obstruction, map_pow, quartic, map_mul, map_add] using
    ((tangent_iff g).mp he).2.square

theorem quartic_survives [Nontrivial R] : obstruction R ∉ symmetric R := by
  let ε := DualNumber.eps (R := R)
  let x := pt ε (-ε) 0 0 0 0 0 1
  let v := pt 1 1 1 1 1 ε (-ε) 0
  let g := atPt (TrivSqZeroExt.inlHom R R) x v 0
  have hv : Tangent x v := by
    constructor <;> intro i <;> cases i <;>
      simp [x, v, pt, eqs, dir, ε, DualNumber.eps_mul_eps]
  have h : symmetric R ≤ RingHom.ker g := by
    rw [tangent_iff]
    simpa only [g, at_base, at_vel, at_scale, eq_self, true_and] using hv
  intro hmem
  have hz : g (obstruction R) = 0 := h hmem
  have hε : ε = 0 := by simpa [obstruction, quartic, g, x, v, pt] using hz
  have h₁ := congrArg TrivSqZeroExt.snd hε
  simp [ε] at h₁

/-- Strict containment, equal radicals and an explicit nonzero square-zero
class. Both ideals include the scale parameter itself. -/
theorem counterexample (k : Type*) [CommRing k] [Nontrivial k] :
    symmetric k < starIdeal k ∧ (symmetric k).radical = (starIdeal k).radical ∧
    obstruction k ∈ starIdeal k ∧ obstruction k ∉ symmetric k ∧
    obstruction k ^ 2 ∈ symmetric k :=
  ⟨lt_of_le_not_ge comparison (fun h => quartic_survives (h quartic_mem)),
   same_radical, quartic_mem, quartic_survives, square_mem⟩

end Witness

end StarExample
