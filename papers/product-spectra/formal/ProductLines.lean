module

public import ProductPeaks

/-! Uniform exponent functions for Liouville targets, including every constant between zero and one. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ} {G L : ℕ → ℝ} {C : ℕ → Node} {v t X : ℝ}


theorem infinite_line (hv : 2 ≤ v) (hl : 1 < l) (hl' : v-1 ≤ l) :
    ∃ z : ℝ, Liouville z ∧ HasLine z v l := by
  let f := fun i : ℕ => v+(i:ℝ)
  let G := peaks (v-1) f
  have hg (i : ℕ) : v-1 ≤ G i := peaks_above (f:=f)
    (fun j => show v-1 ≤ v+(j:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) j]) i
  obtain ⟨C,z,h⟩ := chain_exists (G:=G) (fun i => (show 1 ≤ v-1 by linarith).trans (hg i))
    (fun i => le_max_left _ l)
  have hz : Liouville z := by
    apply h.liouville
    intro w
    refine ((peaks_equal (v-1) f).and_eventually
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop w))).mono ?_
    rintro i ⟨hi,hh⟩
    change w ≤ peaks (v-1) f i + 1
    rw [hi]
    unfold f
    linarith
  exact ⟨z,hz,chain_line hl hl' hg (peaks_between _ _) h hz.irrational⟩

theorem constant_line (ha : 0 ≤ a) (hu : a ≤ 1) :
    ∃ z : ℝ, Liouville z ∧ ∀ r : ℝ, 2 ≤ r → uniformOrder z r = a := by
  rcases ha.eq_or_lt with he|ha'
  · obtain ⟨z,hz,h⟩ := infinite_line (le_refl (2:ℝ)) (show (1:ℝ) < 2 by norm_num) (by norm_num)
    refine ⟨z,hz,fun r hr => ?_⟩
    rw [h r hr,← he,max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hr) (by norm_num))]
  let G := fun i : ℕ => (i:ℝ)+2
  let L := fun i : ℕ => G i/a
  have h₂ (i : ℕ) : 2 ≤ G i := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hL (i : ℕ) : G i ≤ L i :=
    le_div_self (by linarith [h₂ i]) ha' hu
  obtain ⟨C,z,h⟩ := chain_exists (fun i => (show (1:ℝ) ≤ 2 by norm_num).trans (h₂ i)) hL
  have hz : Liouville z := by
    apply h.liouville
    intro w
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop w)).frequently.mono
      (fun i hi => by unfold G;linarith)
  refine ⟨z,hz,?_⟩
  intro r hr
  apply h.profile hz.irrational hr (show (1:ℝ) < 2 by norm_num) (fun i =>
    (h₂ i).trans (hL i)) hL ha
  · intro b _ hb
    have hp : 0 < a-b := sub_pos.mpr hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((r-1)*a/(a-b)))] with i hi
    have ht : (r-1)*a/(a-b) ≤ G i := hi.trans (by unfold G;linarith)
    unfold L
    field_simp
    linarith only [(div_le_iff₀ hp).mp ht]
  intro k m
  refine ⟨m,le_rfl,?_⟩
  intro i _ _
  unfold L
  rw [mul_div_cancel₀ _ ha'.ne']
  linarith only [hr]

theorem realise_lines : RealiseLines :=
  ⟨fun _ _ _ => finite_line,fun _ _ => infinite_line,fun _ => constant_line⟩

end Sumsets.MulGrid
