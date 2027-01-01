module

public import SpectrumFiniteQuestion

/-! Affine forms with rational coefficients. The first coordinate is the next one to eliminate. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

inductive Form where
  | lit (q : ℚ)
  | term (a : ℚ) (rest : Form)
  deriving Repr

namespace Form

def head : Form → ℚ
  | .lit _ => 0
  | .term a _ => a

def tail : Form → Form
  | .lit q => lit q
  | .term _ f => f

def origin : Form → ℚ
  | .lit q => q
  | .term _ f => f.origin

noncomputable def atPoint : Form → List ℝ → ℝ
  | .lit q, _ => q
  | .term _ f, [] => f.atPoint []
  | .term a f, x :: v => a*x + f.atPoint v

def scale (a : ℚ) : Form → Form
  | .lit q => lit (a*q)
  | .term b f => term (a*b) (f.scale a)

def shift (q : ℚ) : Form → Form
  | .lit r => lit (q+r)
  | .term a f => term a (f.shift q)

def plus : Form → Form → Form
  | .lit q, f => f.shift q
  | .term a f, .lit r => term a (f.shift r)
  | .term a f, .term b g => term (a+b) (plus f g)

def sub (f g : Form) := f.plus (g.scale (-1))

def weaken (f : Form) := term 0 f

def var := term 1 (lit 0)

def extend (f : Form) := f.weaken.weaken

variable (f g : Form) (q : ℚ) (v : List ℝ) (x y : ℝ)

theorem expand : f.atPoint (x::v) = f.head*x + f.tail.atPoint v := by
  cases f <;> simp [atPoint, head, tail]

@[simp] theorem lit_val : (lit q).atPoint v = q := by cases v <;> rfl

@[simp] theorem origin_val : (f.origin : ℝ) = f.atPoint [] := by
  induction f with
  | lit q => rfl
  | term a f ih => exact ih

@[simp] theorem scale_val : (f.scale q).atPoint v = q*f.atPoint v := by
  induction f generalizing v with
  | lit r => simp [scale]
  | term b f ih =>
    cases v <;> simp only [scale,atPoint,ih,Rat.cast_mul]
    ring

@[simp] theorem shift_val : (f.shift q).atPoint v = q+f.atPoint v := by
  induction f generalizing v with
  | lit r => simp [shift]
  | term b f ih =>
    cases v <;> simp only [shift,atPoint,ih]
    ring

@[simp] theorem plus_val : (f.plus g).atPoint v = f.atPoint v + g.atPoint v := by
  induction f generalizing g v with
  | lit q => simp [plus]
  | term a f ih =>
    cases g <;> cases v <;> simp only [plus,atPoint,ih,shift_val,Rat.cast_add] <;> ring

@[simp] theorem sub_val : (f.sub g).atPoint v = f.atPoint v - g.atPoint v := by
  simp [sub,sub_eq_add_neg]

@[simp] theorem weaken_val : f.weaken.atPoint (x::v) = f.atPoint v := by
  simp [weaken,atPoint]

@[simp] theorem var_val : var.atPoint (x::v) = x := by simp [var,atPoint]

@[simp] theorem extend_val : f.extend.atPoint (y::x::v) = f.atPoint v := by
  simp [extend]

end Form

end Sumsets.Spectra.Decide
