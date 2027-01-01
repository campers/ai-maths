module

public import ProductInverse

/-! A continuum of paired tracks with pointwise control of the inverse parameter. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

variable {X : Box} {z D d : ℝ} {r s : ℕ → ℝ}

theorem encode {K : ℕ → Set ℝ} (hK : ∀ n, IsClosed (K n) ∧ MeasureTheory.volume (K n) = 0)
    (hz : Control z D) (h : Schedule z r s) (hX : Fit z D r s 0 X)
    (hD : 16 ≤ D) (hd : 0 ≤ d) (h₁ : d < 1) (he : ∀ n, s n*d ≤ 2) :
    ∃ f : Param → ℝ, SmallInverse d f ∧
      ∀ u, f u ∈ X.body ∧ Track (f u) s ∧ Track (z*f u) r ∧ f u ∉ ⋃ n, K n := by
  let _ : Nonempty Route := ⟨fun u => (X,u)⟩
  have hh (n : ℕ) (Y : Box) (hY : Fit z D r s n Y) :=
    cascade (hK n).1 (hK n).2 hz h n hY hD hd h₁ (he n)
  choose! step hflow hp using hh
  let g (u : Param) : ℕ → Box × Param :=
    Nat.rec (X,u) (fun n t => step n t.1 t.2)
  let F (u : Param) (n : ℕ) := (g u n).1
  let T (u : Param) (n : ℕ) := (g u n).2
  have hF (u) (n) : Fit z D r s n (F u n) := by
    induction n with
    | zero => exact hX
    | succ n ih => exact (hp n _ ih (T u n)).1
  have hG u n : Pair (F u n) (F u (n+1)) z r s n false :=
    (hp n _ (hF u n) (T u n)).2.1
  have hlen u n : (F u n).l ≤ X.l := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      exact (length_le (hF u (n+1)).1 (fun _ hx => ((hG u n).2.2 _ hx).1)).trans ih
  have hex (u) : (⋂ n, (F u n).body).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (F u n).body) (fun n _ hx => ((hG u n).2.2 _ hx).1)
      (fun n => ⟨(F u n).c,show |(F u n).c-(F u n).c| ≤ 2*(F u n).l by
        rw [sub_self,abs_zero]; linarith only [(hF u n).1]⟩)
      (F u 0).compact (fun n => (F u n).compact.isClosed)
  choose f hmem using hex
  have hx u n := mem_iInter.mp (hmem u) n
  have ht u n := ((hG u n).2.2 _ (hx u (n+1))).2
  have miss (u) : f u ∉ ⋃ n, K n := by
    intro hm
    obtain ⟨n,hn⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp (hp n _ (hF u n) (T u n)).2.2 (hx u (n+1)) hn
  refine ⟨f,?_,fun u =>
    ⟨hx u 0,⟨fun n => (F u n).A,hX.2.2.1.1,fun n => (hG u n).1,
      fun n => (ht u n).1⟩,⟨fun n => (F u n).B,hX.2.2.2.1,fun n => (hG u n).2.1,
        fun n => (ht u n).2.1⟩,miss u⟩⟩
  refine inverse_estimate (Real.rpow_pos_of_pos hX.1 d)
    (fun n u v => F u n = F v n) (fun n u v => cost d (F u n) (T u n) (T v n))
    (fun _ _ => ⟨rfl,rfl⟩) ?_ ?_
  · intro n u v
    have hl := (hF u n).1
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ (F u n).l^d)
      (unit_bound _ _)).trans (Real.rpow_le_rpow hl.le (hlen _ _) hd)
  intro n u
  obtain ⟨δ,hδ,hy⟩ := hflow n _ (hF u n) (T u n)
  refine ⟨δ,hδ,?_⟩
  intro v heq
  have hv : f v ∈ (step n (F u n) (T v n)).1.body := by
    rw [heq]
    exact hx v (n+1)
  specialize hy (T v n) _ (hx u (n+1)) _ hv
  rw [show F v (n+1) = (step n (F u n) (T v n)).1 by rw [heq],
    show T v (n+1) = (step n (F u n) (T v n)).2 by rw [heq]]
  exact hy

end Sumsets.MulGrid
