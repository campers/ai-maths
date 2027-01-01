module

public import ProductBranch

/-! Two successive steps, with slightly reduced lower orders for a positive mass gain. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

variable {z D ν d : ℝ} {X V : Box} {r s : ℕ → ℝ}

theorem lower_order (hv : 2 ≤ ν) (hd : 0 ≤ d) (h₁ : d < 1) (he : ν*d ≤ 2) (n : ℕ) :
    ∃ w : ℝ, 2 ≤ w ∧ ν-eps n < w ∧ w ≤ ν ∧ w*d < 2 := by
  have hp := eps_pos n
  refine ⟨max 2 (ν-eps n/2),le_max_left _ _,lt_max_of_lt_right (by linarith),
    max_le hv (by linarith),?_⟩
  rw [max_mul_of_nonneg _ _ hd]
  rcases hd.eq_or_lt with rfl|hd
  · simp
  exact max_lt (by linarith) ((mul_lt_mul_of_pos_right (by linarith : ν-eps n/2 < ν) hd).trans_le he)

theorem in_other (hz : z ≠ 0) {x : ℝ} (h : x ∈ (flip V z⁻¹).body) : z*x ∈ V.body := by
  have hm := mem_flip (X := V) (x := z*x) (inv_ne_zero hz)
  rw [inv_mul_cancel_left₀ hz] at hm
  exact hm.mp h

theorem cascade {H : Set ℝ} (hc : IsClosed H) (hnull : MeasureTheory.volume H = 0)
    (hz : Control z D) (h : Schedule z r s) (n : ℕ) (hX : Fit z D r s n X)
    (hD : 16 ≤ D) (hd : 0 ≤ d) (h₁ : d < 1) (he : s n*d ≤ 2) :
    ∃ f : Route, Flow d X f ∧ ∀ u, Fit z D r s (n+1) (f u).1 ∧
      Pair X (f u).1 z r s n false ∧ Disjoint (f u).1.body H := by
  have h₂ := eps_le n
  have h₃ := eps_pos (n+2)
  have h₄ := eps_drop (n+1)
  have h₅ := eps_drop n
  have h₆ := h.order n
  have h₇ := h.right (Nat.le_succ n)
  have h₀ := h.low n
  have h₁₀ := h.left (Nat.le_succ n)
  let F := s n + eps (n+2)
  let G := r n + eps (n+2)
  have hf : 2 < F := by unfold F; linarith
  have hg : 2 < G := by unfold G; linarith
  have hv : s n < F := by unfold F; linarith
  have hu : r n < G := by unfold G; linarith
  have hf' : F < s n + eps n := by unfold F; linarith
  have hg' : G < r n + eps n := by unfold G; linarith
  obtain ⟨w,hw₀,hw₁,hw₂,hw₃⟩ := lower_order (h₀.trans h₆) hd h₁ he n
  obtain ⟨v,hv₀,hv₁,hv₂,hv₃⟩ := lower_order h₀ hd h₁
    ((mul_le_mul_of_nonneg_right h₆ hd).trans he) n
  have hn : z ∉ Obstruction (r n) w := by
    rintro ⟨t,K,ht,hk,h',hh⟩
    exact h.free n ⟨t,K,ht,hk,h'.trans_le hw₂,hh⟩
  obtain ⟨f,hf₀,hf₁⟩ := broaden hn hz hX (by linarith) (by linarith)
    (by linarith) hw₁ hf (hw₂.trans_lt hv) hf' hf' hg hu hg' hg' n hc hnull hD hw₀ hd h₁.le hw₃
  have hn' : z⁻¹ ∉ Obstruction (r n) v := by
    rintro ⟨t,K,ht,hk,h',_⟩
    nlinarith
  let _ : Nonempty Route := ⟨fun u => (X,u)⟩
  have hh (W : Box) (hW : Fit z D r s n W) :=
    broaden hn' hz.inv (Good.flip hW hz.ne) (by linarith) (by linarith)
      (by linarith) hv₁ hg (hv₂.trans_lt hu) hg'
      (by unfold G; linarith : G < r (n+1)+eps (n+1)) hf (h₆.trans_lt hv) hf'
      (by unfold F; linarith : F < s (n+1)+eps (n+1)) n isClosed_empty (by simp) hD hv₀ hd h₁.le hv₃
  choose! g hflow hpair using hh
  let k (W : Box) := revertRoute z (g W)
  refine ⟨MulGrid.join f k,?_,?_⟩
  · apply hf₀.join _ (fun u => (hf₁ u).1.1)
    · intro u v x hx
      exact (mem_flip hz.ne).mp
        (((hpair _ (hf₁ u).1 v).2.1.2.2 _ (in_other hz.ne hx)).1)
    · intro u
      exact Flow.revert hz.ne (hf₁ u).1.1 (fun v => (hpair _ (hf₁ u).1 v).1.1)
        (hflow _ (hf₁ u).1)
  intro u
  obtain ⟨hW,⟨ha,hb,h₈⟩,hdis⟩ := hf₁ u
  obtain ⟨hV,⟨ha',hb',h₉⟩,_⟩ := hpair _ hW (f u).2
  let W := (f u).1
  let Y := (g W (f u).2).1
  change W.B+1 ≤ Y.A at ha'
  change W.A+1 ≤ Y.B at hb'
  have ht := hV.flip hz.inv.ne
  rw [inv_inv] at ht
  refine ⟨ht,⟨ha.trans (by change W.A ≤ Y.B; linarith only [hb']),
    hb.trans (by change W.B ≤ Y.A; linarith only [ha']),?_⟩,?_⟩
  case refine_2 =>
    refine Set.disjoint_left.mpr fun x hx => Set.disjoint_left.mp hdis ?_
    exact (mem_flip hz.ne).mp (h₉ _ (in_other hz.ne hx)).1
  intro x hx
  obtain ⟨hh,hb₂,ha₂,hn₂,_⟩ := h₉ _ (in_other hz.ne hx)
  rw [inv_mul_cancel_left₀ hz.ne] at ha₂
  obtain ⟨hx₀,ha₁,hb₁,hn₁,hside⟩ := h₈ x ((mem_flip hz.ne).mp hh)
  exact ⟨hx₀,⟨safe_join ha₁ ha₂,hn₁⟩,⟨safe_join hb₁ hb₂,hn₂⟩,hside⟩

end Sumsets.MulGrid
