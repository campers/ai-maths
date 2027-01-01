module

public import SieveStep

/-! Alternate the chosen coordinate twice before changing the orders. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.Sieve

@[expose] def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_le (n : ℕ) : eps n ≤ 1 :=
  div_le_self zero_le_one (by simp)

theorem eps_drop (n : ℕ) : eps (n+1) < eps n :=
  one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

theorem safe_join {x R A B C : ℝ} (h : Safe x R A B) (h' : Safe x R B C) :
    Safe x R A C := by
  intro b a hb hu
  rcases le_total (b:ℝ) B with hh|hh
  · exact h b a hb hh
  · exact h' b a hh hu

variable {X Y : Box} {z r : ℝ} {s : ℕ → ℝ}

@[expose] def Fit (r : ℝ) (s : ℕ → ℝ) (n : ℕ) (X : Box) :=
  X.Good (s n + eps n) (r + eps n)

@[expose] def Pair (X Y : Box) (z r : ℝ) (s : ℕ → ℝ) (n : ℕ) :=
  X.A+1 ≤ Y.A ∧ X.B+1 ≤ Y.B ∧ ∀ x ∈ Y.body, x ∈ X.body ∧
    (Safe x (s n+eps n) X.A Y.A ∧ Near x (s n-eps n) n) ∧
    (Safe (z-x) (r+eps n) X.B Y.B ∧ Near (z-x) (r-eps n) n)

theorem paired_step (hr : 2 ≤ r) (hs : ∀ n, r ≤ s n) (hm : Monotone s)
    (h : ∀ n, z ∉ Obstruction r (s n)) (n : ℕ) (hX : Fit r s n X) :
    ∃ Y : Box, Fit r s (n+1) Y ∧ Pair X Y z r s n := by
  have h₁ := eps_pos n
  have h₂ := eps_le n
  have h₃ := eps_pos (n+2)
  have h₄ := eps_drop (n+1)
  have h₅ := eps_drop n
  have h₆ := hs n
  have h₇ := hm (Nat.le_succ n)
  let F := s n + eps (n+2)
  let G := r + eps (n+2)
  have hf : 2 < F := by unfold F; linarith
  have hg : 2 < G := by unfold G; linarith
  have hv : s n < F := by unfold F; linarith
  have hu : r < G := by unfold G; linarith
  have hf' : F < s n + eps n := by unfold F; linarith
  have hg' : G < r + eps n := by unfold G; linarith
  obtain ⟨W,hW,ha,hb,h₈⟩ := Box.next (h n) hX (by linarith) (by linarith)
    (by linarith : 0 < s n-eps n) (by linarith) hf hv hf' hf' hg hu hg' hg' n
  have hn : z ∉ Obstruction r r := by
    rintro ⟨t,K,ht,hk,h',_⟩
    nlinarith
  obtain ⟨V,hV,ha',hb',h₉⟩ := Box.next hn (hW.flip z) (by linarith) (by linarith)
    (by linarith : 0 < r-eps n) (by linarith) hg hu hg'
    (by unfold G; linarith : G < r+eps (n+1)) hf (h₆.trans_lt hv) hf'
    (by unfold F; linarith : F < s (n+1)+eps (n+1)) n
  change W.B+1 ≤ V.A at ha'
  change W.A+1 ≤ V.B at hb'
  refine ⟨V.flip z,hV.flip z,ha.trans (by change W.A ≤ V.B; linarith),
    hb.trans (by change W.B ≤ V.A; linarith),?_⟩
  intro x hx
  have hx' := Box.mem_flip (z := z) (X := V.flip z) (x := x) |>.mpr hx
  rw [Box.flip_flip] at hx'
  obtain ⟨hh,hb₂,ha₂,hn₂⟩ := h₉ _ hx'
  rw [sub_sub_cancel] at ha₂
  obtain ⟨h₀,ha₁,hb₁,hn₁⟩ := h₈ x (Box.mem_flip.mp hh)
  exact ⟨h₀,⟨safe_join ha₁ ha₂,hn₁⟩,safe_join hb₁ hb₂,hn₂⟩

theorem boxes (hr : 2 ≤ r) (hs : ∀ n, r ≤ s n) (hm : Monotone s)
    (h : ∀ n, z ∉ Obstruction r (s n)) :
    ∃ f : ℕ → Box, (∀ n, Fit r s n (f n)) ∧ ∀ n, Pair (f n) (f (n+1)) z r s n := by
  let I := fun n => {X : Box // Fit r s n X}
  have hg (n) (X : I n) : ∃ Y : I (n+1), Pair X.val Y.val z r s n := by
    obtain ⟨Y,hY,hp⟩ := paired_step hr hs hm h n X.property
    exact ⟨⟨Y,hY⟩,hp⟩
  choose step hstep using hg
  obtain ⟨X,hX⟩ := Box.initial (by linarith [eps_pos 0,hs 0] : 2 < s 0+eps 0)
    (by linarith [eps_pos 0] : 2 < r+eps 0)
  let f : ∀ n, I n := Nat.rec (motive := I) ⟨X,hX⟩ step
  exact ⟨fun n => (f n).val,fun n => (f n).property,fun n => hstep n (f n)⟩

@[expose] def Track (x : ℝ) (s : ℕ → ℝ) : Prop :=
  ∃ A : ℕ → ℝ, 1 ≤ A 0 ∧ (∀ n, A n+1 ≤ A (n+1)) ∧
    ∀ n, Safe x (s n+eps n) (A n) (A (n+1)) ∧ Near x (s n-eps n) n

theorem tracks (hr : 2 ≤ r) (hs : ∀ n, r ≤ s n) (hm : Monotone s)
    (h : ∀ n, z ∉ Obstruction r (s n)) :
    ∃ x, Track x s ∧ Track (z-x) (fun _ => r) := by
  obtain ⟨f,hf,hg⟩ := boxes hr hs hm h
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (f n).body) (fun n _ hak => ((hg n).2.2 _ hak).1)
    (fun n => ⟨(f n).c,show |(f n).c-(f n).c| ≤ 2*(f n).l by
      rw [sub_self,abs_zero]; linarith only [(hf n).1]⟩)
    (f 0).compact (fun n => (f n).compact.isClosed)
  have ht n := ((hg n).2.2 x (mem_iInter.mp hx (n+1))).2
  exact ⟨x,⟨fun n => (f n).A,(hf 0).2.2.1,fun n => (hg n).1,fun n => (ht n).1⟩,
    fun n => (f n).B,(hf 0).2.2.2.1,fun n => (hg n).2.1,fun n => (ht n).2⟩

end Sumsets.Sieve
