module

public import SieveChoice

/-! From a numerator to a closed interval. The two height cuts need not coincide. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.Sieve

structure Box where
  c : ℝ
  l : ℝ
  A : ℝ
  B : ℝ

namespace Box
variable {z r ν v R F U G R' U' : ℝ} {X Y : Box}

@[expose] def body (X : Box) : Set ℝ := {x | |x-X.c| ≤ 2*X.l}

@[expose] def flip (X : Box) (z : ℝ) : Box := ⟨z-X.c,X.l,X.B,X.A⟩

@[simp] theorem flip_flip (X : Box) (z : ℝ) : (X.flip z).flip z = X := by
  simp [flip]

@[simp] theorem mem_flip {x : ℝ} : z-x ∈ (X.flip z).body ↔ x ∈ X.body := by
  simp only [body,flip,mem_ofPred_eq,sub_sub_sub_cancel_left,abs_sub_comm X.c x]

theorem compact (X : Box) : IsCompact X.body := by
  rw [show X.body = Icc (X.c-2*X.l) (X.c+2*X.l) by
    ext x
    simp only [body,mem_ofPred_eq,abs_le,mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith]
  exact isCompact_Icc

@[expose] def Good (X : Box) (R U : ℝ) : Prop :=
  0 < X.l ∧ 2*X.l < 1 ∧ 1 ≤ X.A ∧ 1 ≤ X.B ∧
    fee R X.l X.A ≤ X.l/8 ∧ fee U X.l X.B ≤ X.l/8

theorem initial (hr : 2 < R) (hu : 2 < U) : ∃ X : Box, X.Good R U := by
  obtain ⟨A,hA,hA'⟩ := low_cut (by norm_num : (0:ℝ)<1/8) hr
  obtain ⟨B,hB,hB'⟩ := low_cut (by norm_num : (0:ℝ)<1/8) hu
  exact ⟨⟨0,1/8,A,B⟩,by norm_num,by norm_num,hA,hB,hA',hB'⟩

theorem Good.flip (h : X.Good R U) (z : ℝ) : (X.flip z).Good U R := by
  obtain ⟨hl,hg,hA,hB,hA',hB'⟩ := h
  exact ⟨hl,hg,hB,hA,hB',hA'⟩

@[expose] def Move (X Y : Box) (z R U v : ℝ) (n : ℕ) : Prop :=
  X.A+1 ≤ Y.A ∧ X.B+1 ≤ Y.B ∧ ∀ x ∈ Y.body, x ∈ X.body ∧
    Safe x R X.A Y.A ∧ Safe (z-x) U X.B Y.B ∧ Near x v n

theorem next (h : z ∉ Obstruction r ν) (hX : X.Good R U)
    (hr : 0 < r) (hv : 1 ≤ ν) (hg : 0 < v) (hgv : v < ν)
    (hf : 2 < F) (hν : ν < F) (hf₁ : F < R) (hf₂ : F < R')
    (hu : 2 < G) (hg' : r < G) (hu₁ : G < U) (hu₂ : G < U') (n : ℕ) :
    ∃ Y : Box, Y.Good R' U' ∧ Move X Y z R U v n := by
  obtain ⟨hl,hl',hA,hB,hA',hB'⟩ := hX
  have hs : Ready X.l X.A R F := ⟨hA,hf,hf₁,hA'⟩
  have ho : Ready X.l X.B U G := ⟨hB,hu,hu₁,hB'⟩
  obtain ⟨C,hc,hP⟩ := choose_grid h hs ho hl hl' hv hν hr hg' X.c
  have hv' := zero_lt_one.trans_le hv
  have hf' : 0 < F := by linarith
  have hu' : 0 < G := by linarith
  have h₁ := div_pos hv' hf'
  have h₂ := div_pos hv' hu'
  have h₃ := reset (hf.trans hf₂) h₁ (show ν < ν/F*R' by
    exact (div_mul_cancel₀ ν hf'.ne').symm.trans_lt (mul_lt_mul_of_pos_left hf₂ h₁))
  have h₄ := reset (hu.trans hu₂) h₂ (show ν < ν/G*U' by
    exact (div_mul_cancel₀ ν hu'.ne').symm.trans_lt (mul_lt_mul_of_pos_left hu₂ h₂))
  have h₅ := (tendsto_rpow_atTop h₁).eventually (eventually_ge_atTop (X.A+1))
  have h₆ := (tendsto_rpow_atTop h₂).eventually (eventually_ge_atTop (X.B+1))
  have h₇ := ((tendsto_rpow_atTop hv').const_div_atTop 1).eventually (ge_mem_nhds hl)
  obtain ⟨P,⟨p,m,hp,hp',hm,hs',ho'⟩,ha,hb,hu',hv'',he,hh,hp₀,hn⟩ :=
    (hP.and_eventually (h₃.and (h₄.and (h₅.and (h₆.and (h₇.and
      ((force hc hg hgv).and ((eventually_ge_atTop 1).and
        (eventually_ge_atTop (n:ℝ)))))))))).exists
  have hp₁ := zero_lt_one.trans_le hp₀
  have hhalf : 2*half P ν = 1/P^ν := by unfold half; ring
  refine ⟨⟨(m:ℝ)/p,half P ν,P^(ν/F),P^(ν/G)⟩,?_,hu',hv'',?_⟩
  · refine ⟨show 0 < half P ν by unfold half; positivity,?_,?_,?_,ha,hb⟩
    · change 2*half P ν < 1
      linarith only [hhalf,he,hl',hl]
    · exact le_trans (by linarith : 1 ≤ X.A+1) hu'
    · exact le_trans (by linarith : 1 ≤ X.B+1) hv''
  intro x hx
  change |x-(m:ℝ)/p| ≤ 2*half P ν at hx
  rw [hhalf] at hx
  refine ⟨?_,safe_source hm hs' hx,safe_opposite hm ho' hx,p,m,
    by exact_mod_cast (hn.trans hp.le),by exact_mod_cast hp₀.trans_lt hp,hx.trans_lt (hh p hp hp')⟩
  have hmm : |(m:ℝ)/p-X.c| ≤ X.l := hm
  exact (abs_sub_le x ((m:ℝ)/p) X.c).trans ((add_le_add (hx.trans he) hmm).trans
    (by linarith))

end Box
end Sumsets.Sieve
