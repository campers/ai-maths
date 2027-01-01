module

public import ProductRun

/-! Rational centres at the start of each prescribed run. Every sufficiently close rational is one of them. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ} {G L : ℕ → ℝ} {C : ℕ → Node} {v t X : ℝ}

structure Chain (G L : ℕ → ℝ) (C : ℕ → Node) (z : ℝ) : Prop where
  start : C 0 = root
  step : ∀ n, Run (C n) (C (n+1)) (G n) (L n)
  limit : ∀ n, z ∈ zone (C n)

theorem chain_exists (hg : ∀ i, 1 ≤ G i) (hl : ∀ i, G i ≤ L i) :
    ∃ C z, Chain G L C z := by
  classical
  choose f hf using fun i c => run_exists c (hg i) (hl i)
  let C : ℕ → Node := Nat.rec root f
  have hs (n : ℕ) : Run (C n) (C (n+1)) (G n) (L n) := hf n (C n)
  have hc (n : ℕ) : IsCompact (zone (C n)) := isCompact_closedBall _ _
  have hn (n : ℕ) : (zone (C n)).Nonempty := by
    exact ⟨(C n).x,in_zone.mpr (by rw [sub_self,abs_zero];positivity)⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => zone (C n)) (fun n => (hs n).nest) hn (hc 0) (fun n => (hc n).isClosed)
  exact ⟨C,z,rfl,hs,mem_iInter.mp hz⟩

variable (h : Chain G L C z)
include h

theorem Chain.mono : StrictMono fun i => (C i).Q :=
  strictMono_nat_of_lt_succ fun n => (lt_add_one _).trans_le (h.step n).grow

theorem Chain.diverges : Tendsto (fun i => (C i).Q) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (add_le_add_left ih 1).trans (h.step n).grow

theorem Chain.first : (C 0).Q = 1 := by rw [h.start];simp [root,Q]

theorem Chain.cross (hx : 1 ≤ X) : ∃ n, (C n).Q ≤ X ∧ X < (C (n+1)).Q := by
  classical
  have he : ∃ n, X < (C n).Q := (h.diverges.eventually (eventually_gt_atTop X)).exists
  have hh := Nat.find_spec he
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h₁;rw [h₁,h.first] at hh;exact hx.not_gt hh)
  exact ⟨k,le_of_not_gt (Nat.find_min he (by omega)),by rw [hk] at hh;exact hh⟩

theorem Chain.before (hx : 1 < X) : ∃ n, (C n).Q < X ∧ X ≤ (C (n+1)).Q := by
  classical
  have he : ∃ n, X ≤ (C n).Q := (h.diverges.eventually (eventually_ge_atTop X)).exists
  have hh := Nat.find_spec he
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h₁;rw [h₁,h.first] at hh;exact hx.not_ge hh)
  exact ⟨k,lt_of_not_ge (Nat.find_min he (by omega)),by rw [hk] at hh;exact hh⟩

theorem Chain.identify (hq : |z-(q:ℝ)| ≤ 1/(25*(q.den:ℝ)^2)) :
    ∃ n, (q:ℝ) = (C n).x ∧ (q.den:ℝ) = (C n).Q := by
  obtain ⟨n,hn,hn'⟩ := h.cross (show 1 ≤ 4*(q.den:ℝ) by linarith [Back.den q])
  exact ⟨n,(h.step n).centres _ (h.limit _) q hn hn' hq⟩

theorem Chain.exact_error (i : ℕ) :
    1/(20*(C i).Q^(G i+1)) ≤ |z-(C i).x| ∧ |z-(C i).x| ≤ 1/(C i).Q^(G i+1) :=
  (h.step i).precision z (h.limit (i+1))

end Sumsets.MulGrid
