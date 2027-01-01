module

public import ProductPackingQuestion

/-! Packing premeasure of sets whose closure has positive length. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise ENNReal Topology MeasureTheory
namespace Sumsets.Packing

variable {A : Set ℝ} {c h δ d : ℝ}

/-- Before the doubled closed intervals exhaust the length of the closure,
another centre can be added. No measurability or boundedness of A is needed. -/
theorem many_intervals (hc : ENNReal.ofReal c < volume (closure A)) (hh : 0 < h) :
    ∃ F : Finset ℝ, valid A h F (fun _ => h) ∧ c ≤ (F.card:ℝ) * (2*h) := by
  classical
  by_contra! hsmall
  have step : ∀ n : ℕ, ∃ F : Finset ℝ, valid A h F (fun _ => h) ∧ F.card = n := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp [valid], rfl⟩
    | succ n ih =>
      obtain ⟨F,hF,hcard⟩ := ih
      let C := fun x : ℝ => Icc (x-h) (x+h)
      have vol : volume (⋃ x ∈ F, C x) < volume (closure A) := by
        calc
          _ ≤ ∑ x ∈ F, volume (C x) := measure_biUnion_finset_le F C
          _ = ENNReal.ofReal ((F.card:ℝ) * (2*h)) := by
            have e : ∀ x : ℝ, volume (C x) = ENNReal.ofReal (2*h) := fun x => by
              rw [show C x = Icc (x-h) (x+h) from rfl, Real.volume_Icc]
              congr 1
              ring
            simp_rw [e]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
            simp
          _ < volume (closure A) := lt_of_le_of_lt
            (ENNReal.ofReal_le_ofReal (hsmall F hF).le) hc
      have missing : ¬ A ⊆ ⋃ x ∈ F, C x :=
        fun hs => vol.not_ge (measure_mono (closure_minimal hs
          (isClosed_biUnion_finset fun _ _ => isClosed_Icc)))
      obtain ⟨y,hy,hout⟩ := Set.not_subset.mp missing
      have sep : ∀ x ∈ F, y ∉ C x :=
        fun x hx hxy => hout (mem_iUnion₂.mpr ⟨x,hx,hxy⟩)
      have hyF : y ∉ F := fun hm => sep y hm ⟨by linarith,by linarith⟩
      refine ⟨insert y F, ?_, by rw [Finset.card_insert_of_notMem hyF,hcard]⟩
      unfold valid
      rw [Finset.coe_insert]
      refine ⟨Set.insert_subset hy hF.1, fun _ _ => ⟨hh, le_rfl⟩,
        hF.2.2.insert ?_⟩
      intro x hx _
      apply Set.disjoint_left.mpr
      rintro z ⟨hyz,hzy⟩ ⟨hxz,hzx⟩
      exact sep x hx ⟨by linarith,by linarith⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(2*h))
  obtain ⟨F,hF,hcard⟩ := step n
  rw [← hcard] at hn
  exact (hsmall F hF).not_ge ((div_lt_iff₀ (by positivity)).mp hn).le

theorem power_zero (hd : 0 < d) :
    Tendsto (fun h : ℝ => h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he := (Real.continuous_rpow_const hd.le).tendsto 0
  rw [Real.zero_rpow hd.ne'] at he
  exact tendsto_nhdsWithin_of_tendsto_nhds he

theorem content_top (ha : 0 < volume (closure A)) (hd : d < 1) (hδ : 0 < δ) :
    content d δ A = ∞ := by
  obtain ⟨c,_,hp,hc⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
  by_contra hfin
  have tend := (power_zero (sub_pos.mpr hd)).const_mul (2*(content d δ A).toReal)
  rw [mul_zero] at tend
  apply (ENNReal.ofReal_pos.mp hp).not_ge
  apply ge_of_tendsto tend
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hδ)]
    with h hh hle
  change 0 < h at hh
  obtain ⟨F,hF,hcard⟩ := many_intervals hc hh
  have ok : valid A δ F (fun _ => h) := ⟨hF.1,fun _ _ => ⟨hh,hle⟩,hF.2.2⟩
  have cost : (F.card:ℝ) * h^d ≤ (content d δ A).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    refine le_iSup_of_le F (le_iSup_of_le (fun _ => h) (le_iSup_of_le ok ?_))
    simp
  calc
    c ≤ (F.card:ℝ) * (2*h) := hcard
    _ = 2*((F.card:ℝ)*h^d) * h^(1-d) := by
      rw [mul_assoc 2, mul_assoc, ← Real.rpow_add hh, add_sub_cancel, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem mass_top (ha : ThickCover A) (hd : d < 1) : mass d A = ∞ := by
  refine eq_top_iff.mpr (le_iInf fun U => le_iInf fun hu => ?_)
  obtain ⟨n,hn⟩ := ha U hu
  exact le_trans (show ∞ ≤ pre d (U n) from
    le_iInf fun _ => le_iInf fun h => (content_top hn hd h).ge) (le_tsum (fun j => pre d (U j)) n)

end Sumsets.Packing
