module

public import ProductTrough
public import ProductRowsQuestion

/-! Insert larger jumps at the squares. The progressively longer runs between them determine the uniform exponents. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ} {G L : ℕ → ℝ} {C : ℕ → Node} {v t X : ℝ}

open scoped Classical

@[expose] def peaks (v : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  if ∃ j : ℕ, i = j^2 then f i else v

variable {f : ℕ → ℝ}

theorem peaks_above (hf : ∀ i, v ≤ f i) (i : ℕ) : v ≤ peaks v f i := by
  unfold peaks
  split
  · exact hf _
  exact le_rfl

theorem peaks_equal (v : ℝ) (f : ℕ → ℝ) : ∃ᶠ i in atTop, peaks v f i = f i := by
  apply frequently_atTop.mpr
  intro n
  exact ⟨n^2,by nlinarith,ite_eq_left ⟨n,rfl⟩⟩

theorem peaks_between (v : ℝ) (f : ℕ → ℝ) (k m : ℕ) :
    ∃ n ≥ m, ∀ i, n ≤ i → i < n+k → peaks v f i = v := by
  refine ⟨(m+k)^2+1,by have : m^2 ≤ (m+k)^2 := Nat.pow_le_pow_left (by omega) 2; nlinarith,?_⟩
  intro i hl hu
  refine ite_eq_right ?_
  rintro ⟨j,rfl⟩
  rcases le_or_gt j (m+k) with hj|hj
  · exact (Nat.lt_of_succ_le hl).not_ge (Nat.pow_le_pow_left hj 2)
  exact hu.not_ge (le_trans (show (m+k)^2+1+k ≤ (m+k+1)^2 by nlinarith)
    (Nat.pow_le_pow_left hj 2))

theorem chain_line (hl : 1 < l) (hl' : v-1 ≤ l)
    (hmin : ∀ i, v-1 ≤ G i)
    (hseq : ∀ k m : ℕ, ∃ n ≥ m, ∀ i, n ≤ i → i < n+k → G i = v-1)
    (h : Chain G (fun i => max (G i) l) C z) (hz : Irrational z) :
    HasLine z v l := by
  intro r hr
  have hp : 0 < l := by linarith
  apply h.profile hz hr hl (fun i => le_max_right _ _) (fun i => le_max_left _ _)
    (le_max_left _ _)
  · intro d hd hd'
    have hd₁ : d*l < v-r := (lt_div_iff₀ hp).mp
      ((lt_max_iff.mp hd').resolve_left hd.not_gt)
    have hd₂ : d < 1 := lt_of_mul_lt_mul_right (by linarith) hp.le
    refine Eventually.of_forall fun i => ?_
    rcases le_total l (G i) with h₁|h₁
    · rw [max_eq_left h₁]
      have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mpr h₁) (sub_pos.mpr hd₂).le
      linarith only [hh,hd₁,hl']
    · rw [max_eq_right h₁]
      linarith only [hd₁,hmin i]
  intro k m
  obtain ⟨n,hn,hm⟩ := hseq k m
  refine ⟨n,hn,?_⟩
  intro i hi hi'
  change G i + 1 ≤ max 0 ((v-r)/l) * max (G i) l + r
  rw [hm _ hi hi',max_eq_right hl']
  linarith only [(div_le_iff₀ hp).mp (le_max_right (0:ℝ) ((v-r)/l))]

theorem finite_line (hw : 2 < w) (hv : 2 ≤ v) (hu : v ≤ w) (hl : 1 < l)
    (hl' : v-1 ≤ l) : ∃ z ∈ Exact w, HasLine z v l := by
  let f : ℕ → ℝ := fun _ => w-1
  let G := peaks (v-1) f
  have hg (i : ℕ) : v-1 ≤ G i := peaks_above (f:=f) (fun _ => show v-1 ≤ w-1 by linarith) i
  obtain ⟨C,z,h⟩ := chain_exists (G:=G) (fun i => (show 1 ≤ v-1 by linarith).trans (hg i))
    (fun i => le_max_left _ l)
  have hz : z ∈ Exact w := by
    apply h.realises hw.le
    · intro i
      unfold G peaks f
      split <;> linarith
    · exact (peaks_equal (v-1) f).mono fun i hi => by
        change w ≤ peaks (v-1) f i + 1
        rw [hi];unfold f;linarith
  exact ⟨z,hz,chain_line hl hl' hg (peaks_between _ _) h
    ((finite_agreement hw.le ▸ hz : z ∈ W w).1)⟩

end Sumsets.MulGrid
