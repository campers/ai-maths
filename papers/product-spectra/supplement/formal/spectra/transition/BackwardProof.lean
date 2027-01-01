module

public import BackwardInterval

/-! Proposition 8 for every real parameter, including both boundaries of the full-length branch. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Inverse
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c N : ℝ} {n i : ℕ}

theorem proposition_eight : PropositionEight := by
  intro N n hN hn
  dsimp only
  obtain ⟨hc,_,he⟩ := large hN
  have hδ := strictly_between hc hn
  have hB := increasing hc hn
  obtain ⟨h₁,h₂⟩ := ends hc hn
  have hl := left_mem_Icc.mpr hδ.le
  have hu := right_mem_Icc.mpr hδ.le
  refine ⟨?_,hδ,?_,continuous hc hn,hB,h₁,h₂,?_,?_,?_⟩
  · intro d
    rw [hit_eq hc hn,endpoint hc hn]
  · intro d hd
    obtain ⟨θ,hθ,rfl⟩ := covered hc hn hd
    have H := arc hc hn hθ
    refine ⟨⟨_,(costs_cross H).equations⟩,?_⟩
    intro u hu
    have U := (costs_cross H).certify hu H.rate
    exact ⟨U,U.value_eq H.rate,fun _ V => U.same V H.rate⟩
  · rw [← h₁,← h₂]
    exact hB hl hu hδ
  · intro hlow hhigh
    rw [product_time hc hn] at hlow hhigh
    rw [endpoint hc hn]
    have H := (standard hc hn).drive (Or.inr rfl) zero_lt_one (hlow.trans_eq he.symm)
      (by rw [he,factor,ite_eq_left rfl];exact hhigh)
    exact of_selected hN ⟨n,1,H⟩
  intro hlow hhigh
  have l := hlow
  have u := hhigh
  rw [product_time hc hn] at l
  rw [product_time hc (by omega)] at u
  obtain ⟨θ,hθ,hq⟩ := transition hc hn l u
  have H := arc hc hn (Ioo_subset_Icc_self hθ)
  have h := H.drive (Or.inl (by omega)) hθ.1 (hq.trans he.symm).le
    (by rw [he,factor,ite_eq_right hθ.2.ne,one_mul];exact hq.ge)
  have hd := of_selected hN ⟨n+1,θ,h⟩
  have hm := within hc hn (Ioo_subset_Icc_self hθ)
  have hv := (price H).trans hq
  rw [hd]
  constructor
  · exact ⟨hm.1.lt_of_ne (fun heq => hlow.ne (h₁.symm.trans ((congrArg _ heq).trans hv))),
      hm.2.lt_of_ne (fun heq => hhigh.ne (hv.symm.trans ((congrArg _ heq).trans h₂)))⟩
  intro d hdd
  exact ⟨fun heq => hB.injOn (Ioo_subset_Icc_self hdd) hm (heq.trans hv.symm),
    fun heq => heq.symm ▸ hv⟩

end Sumsets.Spectra.IntegerFamily.Inverse
