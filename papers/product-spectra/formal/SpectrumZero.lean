module

public import SpectrumQuestion
public import ProductWindowMass
public import ProductSize
public import ProductRows

/-! The zero case uses nullity on one exact class, without taking a limit of sets. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.MulGrid

variable {W x y a b t z : ℝ} {A B : Set ℝ}

theorem irr (hW : 1 < W) (hz : z ∈ Exact (1+W)) : Irrational z :=
  (finite_agreement (show 2 ≤ 1+W by linarith) ▸ hz : z ∈ Sumsets.W (1+W)).1

theorem size.nonempty {d : ℝ} (h : size A d) : A.Nonempty := by
  by_contra! he
  have e := h.2.1
  rw [he,dimH_empty] at e
  exact (ENNReal.ofReal_pos.mpr h.1).ne e

theorem size.between {d : ℝ} {C : Set ℝ} (h : size A d) (h₁ : A ⊆ B)
    (h₂ : B ⊆ C) (hu : dimH C ≤ ENNReal.ofReal d) : size B d :=
  ⟨h.1,le_antisymm ((dimH_mono h₂).trans hu) (h.2.1.ge.trans (dimH_mono h₁)),
    large_mono h.2.2 h₁⟩

theorem zero_on_universal (hz : z ∈ UniversalProducts) (hi : Irrational z) (hx : 1 ≤ x) :
    f z x = 0 := by
  have hr : 2 ≤ 1+x := by linarith
  exact ((uniform_criterion z hi _ hr).2.2.2.2).mp
    (hz _ _ (finite_class hr) liouville_class)

theorem exact_survives {l u : ℝ} (hW : 1 < W) (h : l < u) :
    Survives (2/(1+W)) (Exact (1+W) ∩ Ioo l u) := by
  have hw : 2 < 1+W := by linarith
  have hp : (1:ℝ) ∈ Exact (1+W) * Exact (1+W) :=
    (product_classification _ hw.le).1.symm.subset one_ne_zero
  have hs := ((factor_spectrum.1 _ _ hw.le le_rfl 1 hp).1 l u h).2.2
    ((div_lt_one (by linarith : 0 < 1+W)).mpr hw)
  intro K hK
  exact large_mono (hs K hK) (fun _ he => ⟨⟨he.1.1.1,he.1.2⟩,he.2⟩)

theorem zero_survives (hW : 1 < W) {S : Set ℝ} (hS : ∀ x ∈ S, 1 ≤ x)
    {l u : ℝ} (h : l < u) :
    Survives (2/(1+W)) (levels W S (fun _ => 0) ∩ Ioo l u) := by
  intro K hK
  apply large_drop (exact_survives hW h K hK)
  apply measure_mono_null _ (universal_level (show 2 ≤ 1+W by linarith))
  rintro z ⟨⟨⟨hz,hv⟩,hn⟩,hf⟩
  exact ⟨hz, fun hh => hf ⟨⟨⟨hz,fun _ hx =>
    zero_on_universal hh (irr hW hz) (hS _ hx)⟩,hv⟩,hn⟩⟩

theorem zero_size (hW : 1 < W) {S : Set ℝ} (hS : ∀ x ∈ S, 1 ≤ x) :
    size (levels W S (fun _ => 0)) (2/(1+W)) := by
  have hp : 0 < 2/(1+W) := by
    have : 0 < W := by linarith
    positivity
  have hh := zero_survives hW hS (show (0:ℝ) < 1 by norm_num)
    (fun _ => ∅) (by simp)
  rw [iUnion_empty,sdiff_empty] at hh
  have h := large_mono hh inter_subset_left
  have hsub : levels W S (fun _ => 0) ⊆ Exact (1+W) := fun _ he => he.1
  exact ⟨hp,le_antisymm ((dimH_mono hsub).trans
    (exact_upper (show 2 < 1+W by linarith))) (large_dim hp.le h),h⟩

theorem pair_test : PairTest := by
  intro W x y a b hx hxy hy
  have h := two_rows.1 (1+W) (1+x) (1+y) a b (by linarith) (by linarith) (by linarith)
  simp only [add_sub_add_left_eq_sub,add_sub_cancel_left] at h
  exact h

end Sumsets.Spectra
