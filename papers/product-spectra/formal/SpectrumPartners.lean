module

public import SpectrumPartnersQuestion
public import SpectrumQuadratics

/-! For both families identify the level sets with actual product constraints, including the maxima. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Degrees
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Polynomial


open Sumsets.MulGrid

theorem partner_rule : PartnerRule := by
  intro z hz r hr
  obtain ⟨_,hn,_,hh,hi⟩ := uniform_criterion z hz r hr
  have hp : 0 < r^2 := by
    have : 0 < r := by linarith
    positivity
  have hm (h : 0 < uniformOrder z r) :
      IsGreatest (partners z r) (r+r^2/uniformOrder z r) := by
    have ha := le_add_of_nonneg_right (a:=r) (div_pos hp h).le
    refine ⟨⟨ha,(hh _ ha).mpr ?_⟩,fun s hs => ?_⟩
    · rw [add_sub_cancel_left,div_mul_cancel₀ _ h.ne']
    have hs' := (le_div_iff₀ h).mpr ((hh _ hs.1).mp hs.2)
    linarith only [hs']
  have hu (h : uniformOrder z r = 0) : partners z r = Ici r := by
    ext s
    refine ⟨fun e => e.1,fun e => ⟨e,(hh s e).mpr ?_⟩⟩
    rw [h,mul_zero]
    exact hp.le
  refine ⟨⟨hu,?_⟩,hi.symm,hm,fun b => ⟨fun hb => ?_,?_⟩⟩
  · intro h
    rcases hn.eq_or_lt with e|e
    · exact e.symm
    have hm' := hm e
    rw [h] at hm'
    have hs := hm'.2 (show r+r^2/uniformOrder z r+1 ∈ Ici r from
      le_trans hm'.1 (le_add_of_nonneg_right zero_le_one))
    exact (lt_add_one _).not_ge hs |>.elim
  · have ha : 0 < uniformOrder z r := by
      rcases hn.eq_or_lt with e|e
      · rw [hu e.symm] at hb
        exact ((lt_add_one b).not_ge (hb.2 (show b+1 ∈ Ici r from
          le_trans hb.1 (le_add_of_nonneg_right zero_le_one)))).elim
      exact e
    rw [hb.unique (hm ha),add_sub_cancel_left]
    have hp' := div_pos hp ha
    exact ⟨lt_add_of_pos_right _ hp',(eq_div_iff hp'.ne').mpr (mul_div_cancel₀ _ ha.ne')⟩
  rintro ⟨hl,he⟩
  have ha := div_pos hp (sub_pos.mpr hl)
  have hm' := hm (he.symm ▸ ha)
  rwa [he,div_div_cancel₀ hp.ne',add_sub_cancel] at hm'

theorem family_link : FamilyLink := by
  constructor
  · intro w hw
    ext z
    unfold ends Three.Family.E
    simp only [mem_ofPred_eq]
    apply and_congr_right
    intro hz
    have he := partner_rule z (irr (by norm_num : (1:ℝ) < 5/2) hz)
    norm_num [he 2 (by norm_num) |>.2.2.2,he 3 (by norm_num) |>.2.2.2,
      he (13/4) (by norm_num) |>.2.2.2,hw,first,y,f]
  intro N hN
  ext z
  unfold ends Three.Family.E
  simp only [mem_ofPred_eq]
  apply and_congr_right
  intro hz
  have he := partner_rule z (irr (by norm_num : (1:ℝ) < 6) hz)
  norm_num [he 4 (by norm_num) |>.2.2.2,he 5 (by norm_num) |>.2.2.2,
    he 6 (by norm_num) |>.2.2.2,hN,second,y,f]

theorem partner_degrees : PartnerDegrees := by
  unfold PartnerDegrees
  rw [family_link.1 _ (by norm_num),family_link.2 _ (by norm_num)]
  convert quadratics using 1
  norm_num [Quadratics]

end Sumsets.Spectra.Degrees
