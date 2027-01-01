module

public import ProductStep

/-! Two changes of scale per level. The first records a freely chosen binary digit. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {X Y : Box} {z D c l : ℝ} {r s : ℕ → ℝ}

structure Schedule (z : ℝ) (r s : ℕ → ℝ) : Prop where
  low : ∀ n, 2 ≤ r n
  order : ∀ n, r n ≤ s n
  left : Monotone r
  right : Monotone s
  free : ∀ n, z ∉ Obstruction (r n) (s n)

@[expose] def Fit (z D : ℝ) (r s : ℕ → ℝ) (n : ℕ) (X : Box) :=
  Good X z D (s n + eps n) (r n + eps n)

@[expose] def Pair (X Y : Box) (z : ℝ) (r s : ℕ → ℝ) (n : ℕ) (b : Bool) :=
  X.A+1 ≤ Y.A ∧ X.B+1 ≤ Y.B ∧ ∀ x ∈ Y.body, x ∈ X.body ∧
    (Safe x (s n+eps n) X.A Y.A ∧ Near x (s n-eps n) n) ∧
    (Safe (z*x) (r n+eps n) X.B Y.B ∧ Near (z*x) (r n-eps n) n) ∧ Side b X.c x

theorem paired (hz : Control z D) (h : Schedule z r s) (n : ℕ) (hX : Fit z D r s n X)
    (b : Bool) : ∃ Y : Box, Fit z D r s (n+1) Y ∧ Pair X Y z r s n b := by
  have h₁ := eps_pos n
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
  obtain ⟨W,hW,ha,hb,h₈⟩ := advance (h.free n) hz hX (by linarith) (by linarith)
    (by linarith : 0 < s n-eps n) (by linarith) hf hv hf' hf' hg hu hg' hg' n b
  have hn : z⁻¹ ∉ Obstruction (r n) (r n) := by
    rintro ⟨t,K,ht,hk,h',_⟩
    nlinarith
  obtain ⟨V,hV,ha',hb',h₉⟩ := advance hn hz.inv (hW.flip hz.ne) (by linarith) (by linarith)
    (by linarith : 0 < r n-eps n) (by linarith) hg hu hg'
    (by unfold G; linarith : G < r (n+1)+eps (n+1)) hf (h₆.trans_lt hv) hf'
    (by unfold F; linarith : F < s (n+1)+eps (n+1)) n false
  change W.B+1 ≤ V.A at ha'
  change W.A+1 ≤ V.B at hb'
  have ht := hV.flip hz.inv.ne
  rw [inv_inv] at ht
  refine ⟨flip V z⁻¹,ht,ha.trans (by change W.A ≤ V.B; linarith),
    hb.trans (by change W.B ≤ V.A; linarith),?_⟩
  intro x hx
  have hx' : z*x ∈ V.body := by
    have hm := (mem_flip (X := V) (x := z*x) hz.inv.ne)
    rw [inv_mul_cancel_left₀ hz.ne] at hm
    exact hm.mp hx
  obtain ⟨hh,hb₂,ha₂,hn₂,_⟩ := h₉ _ hx'
  rw [inv_mul_cancel_left₀ hz.ne] at ha₂
  obtain ⟨hx₀,ha₁,hb₁,hn₁,hside⟩ := h₈ x ((mem_flip hz.ne).mp hh)
  exact ⟨hx₀,⟨safe_join ha₁ ha₂,hn₁⟩,⟨safe_join hb₁ hb₂,hn₂⟩,hside⟩

/-- There are continuum many tracks within each permitted initial interval. -/
theorem branch (hz : Control z D) (h : Schedule z r s) (hX : Fit z D r s 0 X) :
    ∃ f : (ℕ → Bool) → ℝ, Function.Injective f ∧
      ∀ b, f b ∈ X.body ∧ Track (f b) s ∧ Track (z*f b) r := by
  let I := fun n => {Y : Box // Fit z D r s n Y}
  have hg (n) (Y : I n) (b : Bool) : ∃ V : I (n+1), Pair Y.val V.val z r s n b := by
    obtain ⟨V,hV,hp⟩ := paired hz h n Y.property b
    exact ⟨⟨V,hV⟩,hp⟩
  choose step hstep using hg
  let g (b : ℕ → Bool) : ∀ n, I n :=
    Nat.rec (motive := I) ⟨X,hX⟩ (fun n Y => step n Y (b n))
  let F (b : ℕ → Bool) (n : ℕ) := (g b n).val
  have hF b n : Fit z D r s n (F b n) := (g b n).property
  have hG b n : Pair (F b n) (F b (n+1)) z r s n (b n) := hstep n (g b n) (b n)
  have he (b : ℕ → Bool) : (⋂ n, (F b n).body).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (F b n).body) (fun n _ hx => ((hG b n).2.2 _ hx).1)
      (fun n => ⟨(F b n).c,show |(F b n).c-(F b n).c| ≤ 2*(F b n).l by
        rw [sub_self,abs_zero]; linarith only [(hF b n).1]⟩)
      (F b 0).compact (fun n => (F b n).compact.isClosed)
  choose f hmem using he
  have hx b n := mem_iInter.mp (hmem b) n
  have ht b n := ((hG b n).2.2 _ (hx b (n+1))).2
  refine ⟨f,?_,?_⟩
  · intro b b' heq
    have he : ∀ n, g b n = g b' n ∧ b n = b' n := by
      intro n
      induction n with
      | zero =>
        refine ⟨rfl,?_⟩
        have hs := (ht b 0).2.2
        have hs' := (ht b' 0).2.2
        change Side (b 0) X.c (f b) at hs
        change Side (b' 0) X.c (f b') at hs'
        rw [heq] at hs
        cases h₀ : b 0 <;> cases h₁ : b' 0 <;> simp [Side,h₀,h₁] at hs hs' ⊢ <;> linarith
      | succ n ih =>
        have hh : g b (n+1) = g b' (n+1) := by
          change step n (g b n) (b n) = step n (g b' n) (b' n)
          rw [ih.1,ih.2]
        refine ⟨hh,?_⟩
        have hs := (ht b (n+1)).2.2
        have hs' := (ht b' (n+1)).2.2
        rw [heq,show F b (n+1) = F b' (n+1) from congrArg Subtype.val hh] at hs
        cases h₀ : b (n+1) <;> cases h₁ : b' (n+1) <;>
          simp [Side,h₀,h₁] at hs hs' ⊢ <;> linarith
    exact funext fun n => (he n).2
  · intro b
    exact ⟨hx b 0,⟨fun n => (F b n).A,hX.2.2.1.1,fun n => (hG b n).1,
      fun n => (ht b n).1⟩,fun n => (F b n).B,hX.2.2.2.1,fun n => (hG b n).2.1,
        fun n => (ht b n).2.1⟩

end Sumsets.MulGrid
