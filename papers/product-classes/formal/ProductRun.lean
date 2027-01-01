module

public import ProductDigit

/-! A prescribed jump followed by bounded partial quotients up to a second prescribed scale. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ}


/-- Bounded digits between prescribed jumps leave no additional close centres. -/
@[expose] def Quiet (c e : Node) :=
  zone e ⊆ zone c ∧ ∀ z ∈ zone e, ∀ q : ℚ, c.Q ≤ 4*(q.den:ℝ) →
    4*(q.den:ℝ) < e.Q → 1/(25*(q.den:ℝ)^2) < |z-(q:ℝ)|

theorem extend_run {T : ℝ} (n : ℕ) (hc : c.Q ≤ 10*T) (ht : T ≤ c.Q+n) :
    ∃ e : Node, T ≤ e.Q ∧ e.Q ≤ 10*T ∧ c.Q ≤ e.Q ∧ Quiet c e := by
  induction n generalizing c with
  | zero =>
    refine ⟨c,by simpa using ht,hc,le_rfl,Subset.rfl,?_⟩
    exact fun _ _ _ hl hu => (hu.not_ge hl).elim
  | succ n ih =>
    by_cases hs : T ≤ c.Q
    · exact ⟨c,hs,hc,le_rfl,Subset.rfl,fun _ _ _ hl hu => (hu.not_ge hl).elim⟩
    obtain ⟨p,hp⟩ := digit_exists c (le_refl (1:ℝ))
    have h₁ := hp.hi
    rw [Real.rpow_one] at h₁
    push_cast at ht
    obtain ⟨e,hl,hu,hg,he,hm⟩ := ih (c:=p) (by linarith) (by
      linarith only [ht,hp.eight le_rfl,c.one])
    refine ⟨e,hl,hu,by linarith only [hg,hp.eight le_rfl,c.one],he.trans (hp.nest le_rfl),?_⟩
    intro z hz b hb hb'
    rcases lt_or_ge (4*(b.den:ℝ)) p.Q with hj | hj
    · exact lt_of_not_ge (hp.filler (he hz) hb hj)
    exact hm z hz b hj hb'

/-- The constant factors are independent of both powers. -/
structure Run (c e : Node) (g l : ℝ) : Prop where
  grow : c.Q+1 ≤ e.Q
  lo : c.Q^l ≤ e.Q
  hi : e.Q ≤ 10*c.Q^l
  nest : zone e ⊆ zone c
  precision : ∀ z ∈ zone e,
    1/(20*c.Q^(g+1)) ≤ |z-c.x| ∧ |z-c.x| ≤ 1/c.Q^(g+1)
  centres : ∀ z ∈ zone e, ∀ q : ℚ, c.Q ≤ 4*(q.den:ℝ) → 4*(q.den:ℝ) < e.Q →
    |z-(q:ℝ)| ≤ 1/(25*(q.den:ℝ)^2) → (q:ℝ) = c.x ∧ (q.den:ℝ) = c.Q

theorem run_exists (c : Node) (hg : 1 ≤ g) (hl : g ≤ l) :
    ∃ e, Run c e g l := by
  obtain ⟨p,hp⟩ := digit_exists c hg
  obtain ⟨n,hn⟩ := exists_nat_gt (c.Q^l)
  have hb : p.Q ≤ 10*c.Q^l :=
    hp.hi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le c.one hl)
      (by norm_num))
  obtain ⟨e,he,hu,hle,hnest,halt⟩ := extend_run n hb (by linarith [p.one])
  have hc : c.Q+1 ≤ e.Q := by linarith only [hle,hp.eight hg,c.one]
  refine ⟨e,hc,he,hu,hnest.trans (hp.nest hg),fun _ hz => hp.precise hg (hnest hz),?_⟩
  intro z hz q hq hq' ha
  rcases lt_or_ge (4*(q.den:ℝ)) p.Q with h|h
  · exact hp.identify hg (hnest hz) hq h ha
  exact ((halt z hz q h hq').not_ge ha).elim

end Sumsets.MulGrid
