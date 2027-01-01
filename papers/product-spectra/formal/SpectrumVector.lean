module

public import SpectrumSpecialise

/-! A finite collection of scalar multiplication and addition identities survives simultaneously near d. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t : ℝ}


variable {ι : Type} (B : Module.Basis ι (K d) ℝ)

theorem extend_sum {s : Finset ι} (h : (B.repr x).support ⊆ s) {u : ℝ}
    (hz : ev (0 : K d) u = 0) :
    lift B x u = ∑ i ∈ s, ev (B.repr x i) u * B i :=
  Finsupp.sum_of_support_subset _ h _ (by intro i _;rw [hz,zero_mul])

theorem lift_add (hd : Transcendental ℚ d) (x y : ℝ) :
    ∀ᶠ u in 𝓝 d, lift B (x+y) u = lift B x u + lift B y u := by
  classical
  let s := (B.repr x).support ∪ (B.repr y).support
  have he : (B.repr (x+y)).support ⊆ s := by rw [map_add]; exact Finsupp.support_add
  have hx : (B.repr x).support ⊆ s := Finset.subset_union_left
  have hy : (B.repr y).support ⊆ s := Finset.subset_union_right
  have ha := (eventually_all_finset s).mpr (fun i _ => specialise_add hd (B.repr x i) (B.repr y i))
  have hz : ∀ᶠ u in 𝓝 d, ev (0 : K d) u = 0 := by
    simpa only [Rat.cast_zero] using fixed hd 0 0 (by simp)
  filter_upwards [ha,hz] with u hu h₀
  rw [extend_sum B he h₀,extend_sum B hx h₀,extend_sum B hy h₀,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_add,add_apply,hu i hi,add_mul]

theorem lift_mul (hd : Transcendental ℚ d) (r : K d) (x : ℝ) :
    ∀ᶠ u in 𝓝 d, lift B (r*x) u = ev r u * lift B x u := by
  let s := (B.repr x).support
  have he : (B.repr (r*x)).support ⊆ s := by
    change (B.repr (r • x)).support ⊆ s
    rw [map_smul]; exact Finsupp.support_smul
  have ha := (eventually_all_finset s).mpr (fun i _ => specialise_mul hd r (B.repr x i))
  have hz : ∀ᶠ u in 𝓝 d, ev (0 : K d) u = 0 := by
    simpa only [Rat.cast_zero] using fixed hd 0 0 (by simp)
  filter_upwards [ha,hz] with u hu h₀
  rw [extend_sum B he h₀,show lift B x u = _ from extend_sum B (x:=x) (s:=s) le_rfl h₀,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hm : B.repr (r*x) i = r * B.repr x i := by
    change B.repr (r • x) i = _
    rw [map_smul,smul_apply,smul_eq_mul]
  rw [hm,hu i hi,mul_assoc]

end Sumsets.Spectra.Alg
