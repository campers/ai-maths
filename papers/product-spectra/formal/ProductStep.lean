module

public import ProductBox

/-! Choose the source on either side of its centre. This leaves two disjoint choices. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {z D r ν v R U F G R' U' : ℝ} {X Y : Box}

@[expose] def Side (b : Bool) (c x : ℝ) := if b then c < x else x < c

@[expose] def Shift (b : Bool) (X : Box) :=
  if b then X.c + X.l else X.c - X.l

theorem side_interval (b : Bool) (hl : 0 < X.l) {x : ℝ}
    (h : |x-Shift b X| ≤ X.l/2) : x ∈ X.body ∧ Side b X.c x := by
  change |x-X.c| ≤ 2*X.l ∧ _
  cases b <;> simp only [Shift,Side,ite_true,ite_false,Bool.false_eq_true,abs_le] at h ⊢ <;>
    constructor <;> first | constructor <;> linarith | linarith

@[expose] def Step (X Y : Box) (z R U v : ℝ) (n : ℕ) (b : Bool) : Prop :=
  X.A+1 ≤ Y.A ∧ X.B+1 ≤ Y.B ∧ ∀ x ∈ Y.body, x ∈ X.body ∧
    Safe x R X.A Y.A ∧ Safe (z*x) U X.B Y.B ∧ Near x v n ∧ Side b X.c x

@[expose] def child (P D ν F G a : ℝ) : Box :=
  ⟨a,half P ν/D,P^(ν/F),P^(ν/G)⟩

theorem shift_gap (b : Bool) (hl : 0 < X.l) (hc : 2*X.l < |X.c|) :
    2*(X.l/4) < |Shift b X| := by
    have hh : |X.c-Shift b X| = X.l := by
      cases b <;> simp [Shift,abs_of_pos hl]
    linarith only [hl,hc,hh,abs_sub_abs_le_abs_sub X.c (Shift b X)]

theorem ready (hz : Control z D) (hX : Good X z D R U)
    (hv : 1 ≤ ν) (hg : 0 < v) (hgv : v < ν)
    (hf : 2 < F) (hf₂ : F < R') (hu : 2 < G) (hu₂ : G < U') (n : ℕ) (b : Bool) :
    ∀ᶠ P : ℝ in atTop, ∀ i ∈ Region P (Shift b X) (X.l/4),
      i ∉ Risk 1 P (Shift b X) (X.l/4) R X.A ν F →
      i ∉ Risk z P (Shift b X) (X.l/4) U X.B ν G →
      let Y := child P D ν F G ((i.2:ℝ)/i.1)
      Good Y z D R' U' ∧ Step X Y z R U v n b := by
  have hl := hX.1
  have hc' := shift_gap b hl hX.2.1
  have hd := zero_lt_one.trans_le hz.one
  have hz₀ := abs_pos.mpr hz.ne
  have hv' := zero_lt_one.trans_le hv
  have hf' : 0 < F := by linarith
  have hu' : 0 < G := by linarith
  have h₁ := div_pos hv' hf'
  have h₂ := div_pos hv' hu'
  have h₃ := reset_cost (show 0 < 1/(D*4) by positivity) hd (hf.trans hf₂) h₁
    (show ν < ν/F*R' by
      exact (div_mul_cancel₀ ν hf'.ne').symm.trans_lt (mul_lt_mul_of_pos_left hf₂ h₁))
  have h₄ := reset_cost (show 0 < |z| /(D*4) by positivity) hd (hu.trans hu₂) h₂
    (show ν < ν/G*U' by
      exact (div_mul_cancel₀ ν hu'.ne').symm.trans_lt (mul_lt_mul_of_pos_left hu₂ h₂))
  have h₅ := (tendsto_rpow_atTop h₁).eventually (eventually_ge_atTop (X.A+1))
  have h₆ := (tendsto_rpow_atTop h₂).eventually (eventually_ge_atTop (X.B+1))
  have h₇ := ((tendsto_rpow_atTop hv').const_div_atTop 1).eventually
    (ge_mem_nhds (show 0 < X.l/4 by positivity))
  filter_upwards [h₃,h₄,h₅,h₆,h₇,force (by norm_num : (1:ℝ) ≤ 2) hg hgv,
    eventually_ge_atTop 1,eventually_ge_atTop (n:ℝ)] with P ha hb ha' hb' he hh hp₀ hn
  rintro ⟨p,m⟩ hi hs' ho'
  have hp₁ := zero_lt_one.trans_le hp₀
  have hhalf : 2*(half P ν/D) * D = 1/P^ν := by unfold half;field_simp
  have hhalf' : 0 < half P ν/D := by unfold half; positivity
  have hsize : 2*(half P ν/D) ≤ 1/P^ν :=
    hhalf ▸ le_mul_of_one_le_right (by positivity) hz.one
  have hm : |(m:ℝ)/p-Shift b X| ≤ X.l/4 := hi.2.2
  refine ⟨?_,ha',hb',?_⟩
  · refine ⟨hhalf',?_,?_,?_⟩
    · change 2*(half P ν/D) < |(m:ℝ)/p|
      linarith only [hc',hm,he,hsize,abs_sub_abs_le_abs_sub (Shift b X) ((m:ℝ)/p),
        abs_sub_comm (Shift b X) ((m:ℝ)/p)]
    · change Paid D (half P ν/D/4) _ _
      rwa [show half P ν/D/4 = 1/(D*4)*half P ν by ring]
    · change Paid D (|z| *(half P ν/D/4)) _ _
      rwa [show |z| *(half P ν/D/4) = |z| /(D*4)*half P ν by ring]
  intro x hx
  change |x-(m:ℝ)/p| ≤ 2*(half P ν/D) at hx
  have h₈ := hx.trans hsize
  have h₉ : |z*x-z*((m:ℝ)/p)| ≤ 1/P^ν := by
    rw [← mul_sub,abs_mul,mul_comm]
    exact (mul_le_mul hx hz.hi hz₀.le (by positivity)).trans_eq hhalf
  have hside := side_interval b hl ((abs_sub_le x ((m:ℝ)/p) _).trans
    (show |x-(m:ℝ)/p| + |(m:ℝ)/p-Shift b X| ≤ X.l/2 by linarith only [h₈,he,hm]))
  have ha'' := safe_center (x := x) hi hs' (by simpa only [one_mul] using h₈)
  have hp : P < (p:ℝ) := hi.1
  refine ⟨hside.1,by simpa only [one_mul,child] using ha'',safe_center hi ho' h₉,?_,hside.2⟩
  exact ⟨p,m,by exact_mod_cast hn.trans hp.le,by exact_mod_cast hp₀.trans_lt hp,
    h₈.trans_lt (hh p hp hi.2.1)⟩

theorem advance (h : z ∉ Obstruction r ν) (hz : Control z D) (hX : Good X z D R U)
    (hr : 0 < r) (hv : 1 ≤ ν) (hg : 0 < v) (hgv : v < ν)
    (hf : 2 < F) (hν : ν < F) (hf₁ : F < R) (hf₂ : F < R')
    (hu : 2 < G) (hg' : r < G) (hu₁ : G < U) (hu₂ : G < U') (n : ℕ) (b : Bool) :
    ∃ Y : Box, Good Y z D R' U' ∧ Step X Y z R U v n b := by
  obtain ⟨hl,hc,hs,ho⟩ := hX
  have hc' := shift_gap b hl hc
  have hP := select h hz (show 0 < X.l/4 by positivity) hc' hs ho
    hv hr hf hν hf₁ hu hg' hu₁
  obtain ⟨P,⟨i,hi,hs',ho'⟩,he⟩ := (hP.and_eventually
    (ready hz ⟨hl,hc,hs,ho⟩ hv hg hgv hf hf₂ hu hu₂ n b)).exists
  exact ⟨_,he i hi hs' ho'⟩

end Sumsets.MulGrid
