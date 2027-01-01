module

public import ProductAlignment
public import ProductWindow

/-! A finite run of elementary continued-fraction steps. No assertion about the convergents of a general real number is needed. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ}

@[expose] def zone (c : Node) := Metric.closedBall c.x (1/c.Q^2)

theorem in_zone : z ∈ zone c ↔ |z-c.x| ≤ 1/c.Q^2 := by
  rw [zone,Metric.mem_closedBall,Real.dist_eq]

/-- One jump to a denominator comparable with Q^g. -/
structure Digit (c e : Node) (g : ℝ) : Prop where
  lo : 8*c.Q^g ≤ e.Q
  hi : e.Q ≤ 10*c.Q^g
  space : |e.x-c.x| = 1/(c.Q*e.Q)

theorem digit_exists (c : Node) (hg : 1 ≤ g) : ∃ e : Node, Digit c e g := by
  let k := ⌈8*c.Q^(g-1)⌉₊
  have hk : 8*c.Q^(g-1) ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) < 8*c.Q^(g-1)+1 := Nat.ceil_lt_add_one (by
    have := c.positive; positivity)
  have h₁ := Real.one_le_rpow c.one (sub_nonneg.mpr hg)
  have hk' : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  let e : Node := {
    p := k*c.p+c.a
    q := k*c.q+c.b
    a := c.p
    b := c.q
    pos := Nat.add_pos_left (Nat.mul_pos hk' c.pos) _
    le := (Nat.le_mul_of_pos_left _ hk').trans (Nat.le_add_right _ _)
    det := by
      push_cast
      rw [show c.p*((k:ℤ)*c.q+c.b)-((k:ℤ)*c.p+c.a)*c.q =
            -(c.a*c.q-c.p*c.b) by ring,abs_neg,c.det] }
  have hq : e.Q = (k:ℝ)*c.Q+c.b := by simp [e,Q]
  have hp : (e.p:ℝ) = (k:ℝ)*c.p+c.a := by simp [e]
  have hc := c.positive
  have he := e.positive
  have hgc := Real.rpow_le_rpow_of_exponent_le c.one hg
  rw [Real.rpow_one] at hgc
  have hb : (c.b:ℝ) ≤ c.Q := by exact_mod_cast c.le
  rw [Real.rpow_sub hc,Real.rpow_one] at hk hu
  field_simp at hk hu
  refine ⟨e,⟨by linarith only [hk,hq,Nat.cast_nonneg (α:=ℝ) c.b],by linarith only
    [hu,hq,hgc,hb],?_⟩⟩
  rw [Node.x,Node.x,div_sub_div _ _ he.ne' hc.ne',abs_div,abs_of_pos (mul_pos he hc)]
  rw [mul_comm e.Q c.Q,show (e.p:ℝ)*c.Q-e.Q*(c.p:ℝ) = (c.a:ℝ)*c.Q-c.p*c.b by
    rw [hp,hq];ring,c.det_real]

theorem Digit.eight (h : Digit c e g) (hg : 1 ≤ g) : 8*c.Q ≤ e.Q := by
  have ht := Real.rpow_le_rpow_of_exponent_le c.one hg
  rw [Real.rpow_one] at ht
  linarith only [ht,h.lo]

theorem Digit.bounds (h : Digit c e g) (hg : 1 ≤ g) (he : z ∈ zone e) :
    1/(2*c.Q*e.Q) ≤ |z-c.x| ∧ |z-c.x| ≤ 2/(c.Q*e.Q) := by
  have hp := c.positive
  have hq := e.positive
  have h₁ : 1/e.Q^2 ≤ 1/(2*c.Q*e.Q) := by
    field_simp
    linarith only [h.eight hg,hp]
  have h₂ : 2*(1/(2*c.Q*e.Q)) = 1/(c.Q*e.Q) := by field_simp
  have h₃ : 2/(c.Q*e.Q) = 2*(1/(c.Q*e.Q)) := by ring
  have h₄ := (in_zone.mp he).trans h₁
  constructor <;> linarith only [h₂,h₃,h₄,h.space,abs_sub_le e.x z c.x,
    abs_sub_comm e.x z,abs_sub_le z e.x c.x,abs_nonneg (z-e.x)]

theorem Digit.nest (h : Digit c e g) (hg : 1 ≤ g) : zone e ⊆ zone c := by
  intro z he
  refine in_zone.mpr ((h.bounds hg he).2.trans ?_)
  have hp := c.positive
  have hq := e.positive
  field_simp
  linarith only [h.eight hg,hp]


/-- Any particularly good reduced approximation in this denominator interval
is the initial centre. This also rules out all filler steps. -/
theorem Digit.identify (h : Digit c e g) (hg : 1 ≤ g) (he : z ∈ zone e)
    (hl : c.Q ≤ 4*(q.den:ℝ)) (hu : 4*(q.den:ℝ) < e.Q)
    (ha : |z-(q:ℝ)| ≤ 1/(25*(q.den:ℝ)^2)) :
    (q:ℝ) = c.x ∧ (q.den:ℝ) = c.Q := by
  have hp := c.positive
  have hq := pos q
  have hq' := e.positive
  have hx : (q:ℝ) = c.x := by
    by_contra hn
    rw [rep q,Node.x] at hn
    have hs := Cover.gap hq hp hn
    rw [← rep q] at hs
    change 1/((q.den:ℝ)*c.Q) ≤ |(q:ℝ)-c.x| at hs
    have h₁ : 2/(c.Q*e.Q) < 1/(2*(q.den:ℝ)*c.Q) := by
      field_simp
      norm_num
      exact hu
    have h₂ : 1/(25*(q.den:ℝ)^2) ≤ 1/(2*(q.den:ℝ)*c.Q) := by
      field_simp
      linarith only [hl,hq]
    have h₃ : 2*(1/(2*(q.den:ℝ)*c.Q)) = 1/((q.den:ℝ)*c.Q) := by field_simp
    linarith only [h₁,h₂,h₃,ha,hs,(h.bounds hg he).2,abs_sub_le (q:ℝ) z c.x,
      abs_sub_comm (q:ℝ) z]
  obtain ⟨b,hb,hb'⟩ := primitive_den c
  exact ⟨hx,(show q = b by exact_mod_cast hx.trans hb.symm) ▸ hb'⟩

theorem Digit.precise (h : Digit c e g) (hg : 1 ≤ g) (he : z ∈ zone e) :
    1/(20*c.Q^(g+1)) ≤ |z-c.x| ∧ |z-c.x| ≤ 1/c.Q^(g+1) := by
  have hp := c.positive
  have hq := e.positive
  rw [Real.rpow_add_one hp.ne']
  obtain ⟨hl,hu⟩ := h.bounds hg he
  constructor
  · apply le_trans _ hl
    field_simp
    linarith only [h.hi]
  · apply hu.trans
    field_simp
    linarith only [h.lo,Real.rpow_pos_of_pos hp g]

theorem Digit.filler (h : Digit c e 1) (he : z ∈ zone e)
    (hl : c.Q ≤ 4*(q.den:ℝ)) (hu : 4*(q.den:ℝ) < e.Q)
    (ha : |z-(q:ℝ)| ≤ 1/(25*(q.den:ℝ)^2)) : False := by
  obtain ⟨hx,hq⟩ := h.identify le_rfl he hl hu ha
  rw [hx,hq] at ha
  have hm := (h.precise le_rfl he).1.trans ha
  have hp := c.positive
  rw [show (1:ℝ)+1=2 by norm_num,Real.rpow_two] at hm
  field_simp at hm
  norm_num at hm

end Sumsets.MulGrid
