module

public import ExamplesResidualSign

/-! An interval for the actual Hausdorff dimension from two signed tests. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a θ φ : ℝ} {i j n m : ℕ}

/-- The terminal time at the upper fraction need not lie below the budget.
In that case continuity supplies an intermediate fraction spending it exactly. -/
theorem enclosing_drive (h : 66822 ≤ N) (hn : 1 ≤ n) (ht : 2 ≤ n ∨ θ = 1)
    (hp : 0 < θ) (ho : θ ≤ φ) (hf : φ ≤ 1)
    (hl : elapsed n θ (cOf N) ≤ qOf N)
    (hu : qOf N ≤ second.factor φ*elapsed n φ (cOf N)) :
    ∃ x ∈ Icc θ φ, Drive second (dim N) (cOf N) x n := by
  have hc := large h
  have hunit : Icc θ φ ⊆ unit := Icc_subset_Icc hp.le hf
  have valid {x : ℝ} (hx : x ∈ Icc θ φ) : 2 ≤ n ∨ x = 1 := by
    rcases ht with ht | rfl
    · exact Or.inl ht
    exact Or.inr (le_antisymm (hx.2.trans hf) hx.1)
  have done_at {x : ℝ} (hx : x ∈ Icc θ φ)
      (lo : elapsed n x (cOf N) ≤ qOf N)
      (hi : qOf N ≤ second.factor x*elapsed n x (cOf N)) :
      Drive second (dim N) (cOf N) x n := by
    have H := (cross hc.1 (hunit hx) hn (valid hx)).drive (valid hx)
      (hp.trans_le hx.1) (by rw [hc.2.2];exact lo) (by rw [hc.2.2];exact hi)
    rwa [of_selected h ⟨n,x,H⟩]
  rcases le_total (elapsed n φ (cOf N)) (qOf N) with hle|hle
  · exact ⟨φ,right_mem_Icc.mpr ho,done_at (right_mem_Icc.mpr ho) hle hu⟩
  have ht' : ContinuousOn (fun x => elapsed n x (cOf N)) (Icc θ φ) :=
    cont_elapsed continuousOn_const continuousOn_id (fun _ _ => hc.1)
      (fun _ hx => hunit hx) hn (fun _ hx => valid hx)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc ho ht' ⟨hl,hle⟩
  change elapsed n x (cOf N) = qOf N at he
  refine ⟨x,hx,done_at hx he.le ?_⟩
  rw [he]
  exact le_mul_of_one_le_left (le_trans (by norm_num) hc.2.1) (by
    unfold factor
    split
    · exact ell_gt.le
    exact le_rfl)

theorem enclosed (h : 66822 ≤ N) (hn : 1 ≤ n) (ht : 2 ≤ n ∨ θ = 1)
    (hp : 0 < θ) (ho : θ ≤ φ) (hf : φ ≤ 1)
    (hd : d ∈ domain) (he : e ∈ domain)
    (hx : 0 < residual (cOf N) d θ n) (hy : residual (cOf N) e φ n < 0)
    (hl : second.Q d θ n ≤ qOf N)
    (hu : qOf N ≤ second.factor φ*second.Q e φ n) :
    d < dim N ∧ dim N < e := by
  have hc := (large h).1
  have h₁ : θ ∈ unit := ⟨hp.le,ho.trans hf⟩
  have h₂ : φ ∈ unit := ⟨hp.le.trans ho,hf⟩
  have ht' : 2 ≤ n ∨ φ = 1 :=
    ht.imp_right fun hθ : θ = 1 => le_antisymm hf (hθ.ge.trans ho)
  have L := cross hc h₁ hn ht
  have U := cross hc h₂ hn ht'
  have hr := rate_after hc h₁ hn hd hx
  have hs := rate_before hc h₂ hn ht' he hy
  have hpos : 0 ≤ second.factor φ := by
    unfold factor
    split
    · exact ell_pos.le
    exact zero_le_one
  obtain ⟨x,ha,H⟩ := enclosing_drive h hn ht hp ho hf
    ((time_order hd L.rate h₁ hr.le n).trans hl)
    (hu.trans (mul_le_mul_of_nonneg_left (time_order U.rate he h₂ hs.le n) hpos))
  have G := drive_cross H hc
  exact ⟨hr.trans_le (G.order L le_rfl ha.1),(U.order G le_rfl ha.2).trans_lt hs⟩

end Sumsets.Spectra.IntegerFamily.Intervals
