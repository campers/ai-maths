module

public import StarBase
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Polynomial witnesses for every tangent vector. The two endpoints coincide
at parameter zero. Their difference is a nonzero polynomial scalar times
a polynomial vector specializing to the prescribed vector. At the cone
vertex and on two axes the scalar need not be the parameter itself.
-/

@[expose] public section
noncomputable section
namespace StarExample

abbrev Pt (R : Type*) := Coord → R

def pt {R : Type*} (a b c d e z w t : R) : Pt R
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .z => z
  | .w => w
  | .t => t

section Rings
variable {R : Type*} [CommRing R]

def dir (x v : Pt R) : Rel → R
  | .ab => x .a * v .b + x .b * v .a
  | .cd => x .c * v .d + x .d * v .c
  | .bz => x .b * v .z + x .z * v .b
  | .cz => x .c * v .z + x .z * v .c
  | .aw => x .a * v .w + x .w * v .a
  | .dw => x .d * v .w + x .w * v .d
  | .zw => x .z * v .w + x .w * v .z
  | .ae => x .a * v .e + x .e * v .a - x .t * v .z - x .z * v .t
  | .be => x .b * v .e + x .e * v .b - x .t * v .w - x .w * v .t

def On (x : Pt R) : Prop := ∀ i, eqs x i = 0

def Tangent (x v : Pt R) : Prop := On x ∧ ∀ i, dir x v i = 0

def shift (x v : Pt R) (u : R) : Pt R := fun i => x i + u * v i

theorem expand (x v : Pt R) (u : R) (i : Rel) :
    eqs (shift x v u) i = eqs x i + u * (dir x v i + u * eqs v i) := by
  cases i <;> simp only [eqs, shift, dir] <;> ring

def flip (x : Pt R) : Pt R := pt (x .b) (x .a) (x .d) (x .c) (x .e) (x .w) (x .z) (x .t)

omit [CommRing R] in
@[simp] theorem flip_flip (x : Pt R) : flip (flip x) = x := by
  funext i
  cases i <;> rfl

def invRel : Rel → Rel
  | .ae => .be
  | .be => .ae
  | .bz => .aw
  | .aw => .bz
  | .cz => .dw
  | .dw => .cz
  | i => i

theorem On.rev {x : Pt R} (h : On x) : On (flip x) := by
  intro i
  rw [show eqs (flip x) i = eqs x (invRel i) by
    cases i <;> simp only [eqs, flip, pt, invRel] <;> ring]
  exact h _

theorem Tangent.rev {x v : Pt R} (h : Tangent x v) : Tangent (flip x) (flip v) := by
  refine ⟨h.1.rev, fun i => ?_⟩
  rw [show dir (flip x) (flip v) i = dir x v (invRel i) by
    cases i <;> simp only [dir, flip, pt, invRel] <;> ring]
  exact h.2 _

end Rings

open Polynomial
variable {K : Type*} [Field K]

def Deforms (x v : Pt K) : Prop :=
  ∃ (u : K[X]) (p w : Pt K[X]), u ≠ 0 ∧ u.eval 0 = 0 ∧ On p ∧ On (shift p w u) ∧
    (∀ i, (p i).eval 0 = x i) ∧ ∀ i, (w i).eval 0 = v i

theorem Deforms.rev {x v : Pt K} (h : Deforms x v) : Deforms (flip x) (flip v) := by
  obtain ⟨u,p,w,hu,h₀,hp,hq,hx,hv⟩ := h
  refine ⟨u, flip p, flip w, hu, h₀, hp.rev, ?_, ?_, ?_⟩
  · rw [show shift (flip p) (flip w) u = flip (shift p w u) by
      funext i; cases i <;> rfl]
    exact hq.rev
  · intro i; cases i <;> simp [flip, pt, hx]
  · intro i; cases i <;> simp [flip, pt, hv]

def path (x v q : Pt K) (s : K[X]) : Pt K[X] :=
  fun i => C (x i) + s * (C (v i) + s * C (q i))

def Arc (x v : Pt K) : Prop := ∃ q, ∀ s : K[X], On (path x v q s)

theorem Arc.rev {x v : Pt K} (h : Arc x v) : Arc (flip x) (flip v) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨flip q, fun s => ?_⟩
  rw [show path (flip x) (flip v) (flip q) s = flip (path x v q s) by
    funext i; cases i <;> rfl]
  exact (hq s).rev

theorem combine {x v a b : Pt K} (ha : Arc x a) (hb : Arc x b)
    (hv : ∀ i, a i + b i = v i) : Deforms x v := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨q,hq⟩ := hb
  let w : Pt K[X] := fun i => C (a i) + C (b i) + X * (C (r i) - C (q i))
  refine ⟨X, path x b q (-X), w, X_ne_zero, eval_X, hq _, ?_, ?_, ?_⟩
  · rw [show shift (path x b q (-X)) w X = path x a r X by
      funext i; simp only [shift, path, w]; ring]
    exact hr _
  · intro i; simp [path]
  · intro i; simp [w, hv]

theorem Arc.deforms {x v : Pt K} (h : Arc x v) (hx : On x) : Deforms x v := by
  apply combine h (b := fun _ => 0) _ (fun _ => add_zero _)
  refine ⟨fun _ => 0, fun s i => ?_⟩
  have he : eqs (path x (fun _ => 0) (fun _ => 0) s) i = C (eqs x i) := by
    cases i <;> simp [eqs, path]
  rw [he, hx i, map_zero]

/-- Vanishing of the five coefficients of the defining quadrics on a parabola. -/
theorem makeArc (x v q : Pt K) (h : Tangent x v)
    (h₂ : ∀ i, dir x q i + eqs v i = 0)
    (h₃ : ∀ i, dir v q i = 0) (h₄ : On q) : Arc x v := by
  refine ⟨q, fun s i => ?_⟩
  have H : eqs (path x v q s) i = C (eqs x i) + s * C (dir x v i) +
      s^2 * C (dir x q i + eqs v i) + s^3 * C (dir v q i) + s^4 * C (eqs q i) := by
    cases i <;> simp only [eqs, dir, path, map_add, map_mul, map_sub] <;> ring
  simp [H, h.1 i, h.2 i, h₂ i, h₃ i, h₄ i]

/-- A rank-one matrix with nonzero upper-left pivot. -/
private theorem pivot {a e z t A E Z T : K} (ha : a ≠ 0)
    (h : a*e - t*z = 0) (hv : a*E + e*A - t*Z - z*T = 0) :
    ∃ α ε ζ τ : K, (a*ε + e*α - t*ζ - z*τ) + (A*E - T*Z) = 0 ∧
       A*ε + E*α - T*ζ - Z*τ = 0 ∧ α*ε - τ*ζ = 0 := by
  let r := (a*Z-z*A) / a^2
  refine ⟨0,T*r,A*r,0,?_,by ring,by ring⟩
  dsimp only [r]
  field_simp
  linear_combination a * A * hv - A^2 * h

theorem rankOne {a e z t A E Z T : K}
    (reg : a ≠ 0 ∨ e ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0)
    (h : a*e - t*z = 0) (hv : a*E + e*A - t*Z - z*T = 0) :
    ∃ α ε ζ τ : K, (a*ε + e*α - t*ζ - z*τ) + (A*E - T*Z) = 0 ∧
       A*ε + E*α - T*ζ - Z*τ = 0 ∧ α*ε - τ*ζ = 0 := by
  rcases reg with ha | he | hz | ht
  · exact pivot ha h hv
  · obtain ⟨ε,α,ζ,τ,h₂,h₃,h₄⟩ :=
      pivot (E := A) (A := E) (Z := Z) (T := T) (e := a) (t := t) (z := z) he
        (by linear_combination h) (by linear_combination hv)
    exact ⟨α,ε,ζ,τ,by linear_combination h₂,by linear_combination h₃,by linear_combination h₄⟩
  · obtain ⟨ζ,τ,ε,α,h₂,h₃,h₄⟩ :=
      pivot (E := T) (A := Z) (Z := E) (T := A) (e := t) (t := a) (z := e) hz
        (by linear_combination -h) (by linear_combination -hv)
    exact ⟨α,ε,ζ,τ,by linear_combination -h₂,by linear_combination -h₃,by linear_combination -h₄⟩
  · obtain ⟨τ,ζ,ε,α,h₂,h₃,h₄⟩ :=
      pivot (E := Z) (A := T) (Z := E) (T := A) (e := z) (t := a) (z := e) ht
        (by linear_combination -h) (by linear_combination -hv)
    exact ⟨α,ε,ζ,τ,by linear_combination -h₂,by linear_combination -h₃,by linear_combination -h₄⟩

/-- The quadric component b=c=w=0, ae=tz. -/
theorem arcU {x v : Pt K} (h : Tangent x v)
    (xb : x .b = 0) (xc : x .c = 0) (xw : x .w = 0)
    (vb : v .b = 0) (vc : v .c = 0) (vw : v .w = 0)
    (reg : x .a ≠ 0 ∨ x .e ≠ 0 ∨ x .z ≠ 0 ∨ x .t ≠ 0) : Arc x v := by
  obtain ⟨α,ε,ζ,τ,h₂,h₃,h₄⟩ :=
    rankOne (A := v .a) (E := v .e) (Z := v .z) (T := v .t) reg (h.1 .ae) (h.2 .ae)
  apply makeArc x v (pt α 0 0 0 ε ζ 0 τ) h
  all_goals intro i; cases i <;>
    simp [pt, dir, eqs, xb, xc, xw, vb, vc, vw, h₂, h₃, h₄]

/-- The coordinate component b=d=e=z=w=0. -/
theorem arcF {x v : Pt K}
    (xb : x .b = 0) (xd : x .d = 0) (xe : x .e = 0) (xz : x .z = 0) (xw : x .w = 0)
    (vb : v .b = 0) (vd : v .d = 0) (ve : v .e = 0) (vz : v .z = 0) (vw : v .w = 0) :
    Arc x v := by
  refine ⟨fun _ => 0, fun s i => ?_⟩
  cases i <;> simp [eqs, path, xb, xd, xe, xz, xw, vb, vd, ve, vz, vw]

/-- The two-quadric intersection, including its punctured t-axis. -/
theorem spine {x v : Pt K} (h : Tangent x v)
    (xa : x .a = 0) (xb : x .b = 0) (xc : x .c = 0) (xd : x .d = 0)
    (xz : x .z = 0) (xw : x .w = 0) (reg : x .e ≠ 0 ∨ x .t ≠ 0) : Deforms x v := by
  let r := pt (v .a) 0 0 (v .d) (v .e) (v .z) 0 (v .t)
  let s := pt 0 (v .b) (v .c) 0 0 0 (v .w) 0
  have f := h.2 .ae
  have g := h.2 .be
  simp [dir, xa, xb, xz, xw] at f g
  have hr : Tangent x r := by
    refine ⟨h.1, fun i => ?_⟩
    cases i <;> simp [dir, r, pt, xa, xb, xc, xd, xz, xw, f]
  have hs : Tangent x s := by
    refine ⟨h.1, fun i => ?_⟩
    cases i <;> simp [dir, s, pt, xa, xb, xc, xd, xz, xw, g]
  have ar : Arc x r := arcU hr xb xc xw rfl rfl rfl (by tauto)
  have bs : Arc (flip x) (flip s) :=
    arcU hs.rev xa xd xz rfl rfl rfl (by simp [flip, pt]; tauto)
  apply combine ar (show Arc x s by simpa using bs.rev)
  intro i
  cases i <;> simp [r,s,pt]

theorem atZ {x v : Pt K} (h : Tangent x v) (hz : x .z ≠ 0) : Deforms x v := by
  have xb := (mul_eq_zero.mp (show x .b * x .z = 0 from h.1 .bz)).resolve_right hz
  have xc := (mul_eq_zero.mp (show x .c * x .z = 0 from h.1 .cz)).resolve_right hz
  have xw := (mul_eq_zero.mp (show x .z * x .w = 0 from h.1 .zw)).resolve_left hz
  apply Arc.deforms _ h.1
  apply arcU h xb xc xw _ _ _ (Or.inr (Or.inr (Or.inl hz)))
  · simpa [dir, xb, hz] using h.2 .bz
  · simpa [dir, xc, hz] using h.2 .cz
  · simpa [dir, xw, hz] using h.2 .zw

theorem atA {x v : Pt K} (h : Tangent x v)
    (xz : x .z = 0) (xw : x .w = 0) (ha : x .a ≠ 0) : Deforms x v := by
  have xb : x .b = 0 := by simpa [eqs,ha] using h.1 .ab
  have xe : x .e = 0 := by simpa [eqs,xz,ha] using h.1 .ae
  have vb : v .b = 0 := by simpa [dir,xb,ha] using h.2 .ab
  have vw : v .w = 0 := by simpa [dir,xw,ha] using h.2 .aw
  by_cases xc : x .c = 0
  · by_cases xd : x .d = 0
    · let r := pt (v .a) 0 0 (v .d) (v .e) (v .z) 0 (v .t)
      let s := pt 0 0 (v .c) 0 0 0 0 0
      have f := h.2 .ae
      simp [dir, xe, xz] at f
      have hr : Tangent x r := by
        refine ⟨h.1, fun i => ?_⟩
        cases i <;> simp [dir, pt, r, xb, xc, xd, xe, xz, xw, f]
      have ar := arcU hr xb xc xw rfl rfl rfl (.inl ha)
      have bs : Arc x s := arcF xb xd xe xz xw rfl rfl rfl rfl rfl
      apply combine ar bs
      intro i
      cases i <;> simp [r, s, pt, vb, vw]
    · have vc : v .c = 0 := by simpa [dir, xc, xd] using h.2 .cd
      exact (arcU h xb xc xw vb vc vw (.inl ha)).deforms h.1
  · have xd : x .d = 0 := by simpa [eqs, xc] using h.1 .cd
    have vd : v .d = 0 := by simpa [dir, xc, xd] using h.2 .cd
    have vz : v .z = 0 := by simpa [dir, xc, xz] using h.2 .cz
    have ve : v .e = 0 := by simpa [dir, ha, xe, vz, xz] using h.2 .ae
    exact (arcF xb xd xe xz xw vb vd ve vz vw).deforms h.1

/-- When the transverse quadric degenerates, perturb the w direction by X.
The two summands of the velocity have a denominator w+X. Multiply the
parameter by this denominator before specifying either endpoint. -/
theorem exceptional {x v : Pt K}
    (xa : x .a = 0) (xb : x .b = 0) (xd : x .d = 0) (xe : x .e = 0)
    (xz : x .z = 0) (xw : x .w = 0) (xt : x .t = 0)
    (vd : v .d = 0) (vz : v .z = 0) : Deforms x v := by
  let u := X + C (v .w)
  let p := pt (-X * u * C (v .a)) 0 (C (x .c)) 0 0 0 0
    (X * (C (v .b) * C (v .e) - u * C (v .t)))
  let h := pt (C (v .a)) (C (v .b)) (C (v .c)) 0 (C (v .e)) 0 u (C (v .t))
  refine ⟨X*u,p,h,mul_ne_zero X_ne_zero (X_add_C_ne_zero _), by simp, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [eqs, p, pt]
  · intro i
    cases i <;> simp only [eqs, p, h, shift, pt] <;> ring
  · intro i
    cases i <;> simp [p, pt, xa, xb, xd, xe, xz, xw, xt]
  · intro i
    cases i <;> simp [h, pt, u, vd, vz]

theorem atC {x v : Pt K} (h : Tangent x v) (xa : x .a = 0) (xb : x .b = 0)
    (xz : x .z = 0) (xw : x .w = 0) (hc : x .c ≠ 0) : Deforms x v := by
  have xd : x .d = 0 := by simpa [eqs,hc] using h.1 .cd
  have vd : v .d = 0 := by simpa [dir,xd,hc] using h.2 .cd
  have vz : v .z = 0 := by simpa [dir,xz,hc] using h.2 .cz
  by_cases xe : x .e = 0
  · by_cases xt : x .t = 0
    · exact exceptional xa xb xd xe xz xw xt vd vz
    have vw : v .w = 0 := by simpa [dir,xb,xw,xe,xt] using h.2 .be
    let r := pt (v .a) 0 (v .c) 0 0 0 0 (v .t)
    let s := pt 0 (v .b) 0 0 (v .e) 0 0 0
    have ar : Arc x r := arcF xb xd xe xz xw rfl rfl rfl rfl rfl
    have hs : Tangent x s := by
      refine ⟨h.1, fun i => ?_⟩
      cases i <;> simp [dir, s, pt, xa, xb, xd, xe, xz, xw]
    have bs : Arc (flip x) (flip s) :=
      arcU hs.rev xa xd xz rfl rfl rfl (.inr (.inr (.inr xt)))
    apply combine ar (show Arc x s by simpa using bs.rev)
    intro i
    cases i <;> simp [r, s, pt, vd, vz, vw]
  · have va : v .a = 0 := by simpa [dir,xa,xz,vz,xe] using h.2 .ae
    have r := arcU h.rev xa xd xz va vd vz (.inr (.inl xe))
    exact (show Arc x v by simpa using r.rev).deforms h.1

private theorem delta_ne (a b z w : K) :
    (X + C b) * (X + C z) - C a * C w ≠ 0 := by
  intro h
  have h' : (X^2 + X * C (z + b) + C (b*z-a*w) : K[X]) = 0 := by
    simp only [map_add, map_sub, map_mul]
    linear_combination h
  have := congrArg (fun p : K[X] => p.coeff 2) h'
  simp [coeff_X_pow, coeff_X_mul] at this

/-- At zero perturb two entries. The determinant is monic quadratic,
so the new parameter is nonzero even when the field is finite. -/
theorem vertex (x v : Pt K) (hx : ∀ i, x i = 0) : Deforms x v := by
  let b := X + C (v .b)
  let z := X + C (v .z)
  let δ := b * z - C (v .a) * C (v .w)
  let h := b * C (v .e) - C (v .w) * C (v .t)
  let p := pt (-X * C (v .a) * δ) 0 0 (-X * C (v .d) * δ)
    (-X*z*h) (-X*z*δ) 0 (-X*C (v .a)*h)
  let r := pt (C (v .a)) b (C (v .c)) (C (v .d)) (C (v .e)) z (C (v .w)) (C (v .t))
  refine ⟨X*δ,p,r,mul_ne_zero X_ne_zero (delta_ne _ _ _ _),by simp,?_,?_,?_,?_⟩
  · intro i; cases i <;> simp only [eqs,p,pt] <;> ring
  · intro i
    cases i <;> simp only [eqs,p,r,shift,pt,δ,h] <;> ring
  · intro i; cases i <;> simp [hx,p,pt]
  · intro i; cases i <;> simp [r,pt,b,z]

/-- The global comparison on points, with actual polynomial endpoints. -/
theorem all_fibers {x v : Pt K} (h : Tangent x v) : Deforms x v := by
  by_cases xz : x .z = 0
  · by_cases xw : x .w = 0
    · by_cases xa : x .a = 0
      · by_cases xb : x .b = 0
        · by_cases xc : x .c = 0
          · by_cases xd : x .d = 0
            · by_cases xt : x .t = 0
              · by_cases xe : x .e = 0
                · apply vertex; intro i
                  cases i <;> simp [xa,xb,xc,xd,xe,xz,xw,xt]
                exact spine h xa xb xc xd xz xw (.inl xe)
              exact spine h xa xb xc xd xz xw (.inr xt)
            simpa using (atC h.rev xb xa xw xz xd).rev
          exact atC h xa xb xz xw xc
        simpa using (atA h.rev xw xz xb).rev
      exact atA h xz xw xa
    simpa using (atZ h.rev xw).rev
  exact atZ h xz

end StarExample
