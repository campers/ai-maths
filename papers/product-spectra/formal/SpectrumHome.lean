module

public import SpectrumTravel

/-! Repeated maximum ratios return to the fixed cost with an arbitrarily small excess. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

namespace Flow
open Data Relation

theorem base_ready (h : Permit D d D.W) : D.base + d*(1+D.W) ≤ 2 := by
  have ht := (le_div_iff₀ (show 0 < 1+D.W by linarith only [D.wp])).mp
    (h.2 _ D.mem D.ap).2
  unfold Data.base
  linarith only [ht]

theorem Home.ready (h : Home D v s) (hw : Permit D d D.W) : Ready D d v D.W s :=
  ⟨h.stable,hw,by linarith only [h.price,base_ready hw]⟩

theorem start (B : Budget D d v) : ∃ s, Home D v s :=
  ⟨⟨D.W,D.W,D.base,D.M⟩,⟨⟨D.bp.le,D.ceiling⟩,fun _ hi => ⟨bound hi,le_rfl⟩⟩,
    le_add_of_nonneg_right B.hv.le,rfl⟩

theorem warm (B : Budget D d v) (h : Ready D d v D.W s) :
    ∃ q, Hop D d v s q ∧ q.T = D.W ∧ Ready D d v D.W q ∧
      (q.S-D.base)*q.L = s.S-D.base := by
  let l := (D.W-D.x)/D.a D.x
  have hl : D.W ≤ l := (le_div_iff₀ D.ap).mpr (by linarith only [supply D.mem])
  have hf (i) (hi : i ∈ D.I) : D.a i*l ≤ max (s.U i) (D.W-i) := by
    apply le_max_of_le_right
    rcases (Data.left hi).eq_or_lt with hh|hh
    · subst i
      exact (mul_div_cancel₀ _ D.ap.ne').le
    have he := (div_le_div_iff₀ (sub_pos.mpr (below hi)) (sub_pos.mpr (below D.mem))).mp
      (D.pair _ D.mem i hi hh).2
    unfold l
    rw [← mul_div_assoc,div_le_iff₀ D.ap]
    linarith only [he]
  have hh := proceed h.stable D.limit le_rfl hl h.pays hf
  let q := after s D.W l
  have hc : q.S*l = s.S+D.W-1 := hh.cost
  have he : (q.S-D.base)*l = s.S-D.base := by
    rw [sub_mul,hc]
    suffices D.base*l = D.base+D.W-1 by linarith only [this]
    unfold l
    rw [← mul_div_assoc,div_eq_iff D.ap.ne']
    linarith only [D.balance]
  refine ⟨q,hh,rfl,⟨hh.dst,h.ok,?_⟩,he⟩
  by_cases ht : q.S ≤ D.base
  · linarith only [base_ready h.ok,ht,B.hv]
  have hp := mul_le_mul_of_nonneg_left (D.wide.le.trans hl) (sub_nonneg.mpr (not_le.mp ht).le)
  linarith only [hp,h.pays,he]

theorem return_to_base (B : Budget D d v) (h : Ready D d v D.W s) :
    ∃ q, Path.Move (Hop D d v) s q ∧ Home D v q := by
  have aux (k : ℕ) : ∃ q, Goes D d v s q ∧ Ready D d v D.W q ∧
      q.S-D.base ≤ (1/D.growth)^k := by
    induction k with
    | zero =>
      exact ⟨s,.refl,h,by rw [pow_zero]; linarith only [h.stable.bounds.2,D.bp]⟩
    | succ k ih =>
      obtain ⟨p,hm,hp,he⟩ := ih
      obtain ⟨q,hq,_,hr,hs⟩ := warm B hp
      refine ⟨q,ReflTransGen.tail hm hq,hr,?_⟩
      have hg := zero_lt_one.trans D.gt
      rw [pow_succ,← div_eq_mul_one_div]
      apply le_of_mul_le_mul_right _ hq.pos
      rw [hs]
      exact he.trans ((div_le_iff₀ hq.pos).mp
        (div_le_div_of_nonneg_left (by positivity) hg (hq.lower.trans hq.len)))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one B.hv ((div_lt_one
    (zero_lt_one.trans D.gt)).mpr D.gt)
  obtain ⟨p,hm,hp,he⟩ := aux k
  obtain ⟨q,hq,ht,_,hs⟩ := warm B hp
  refine ⟨q,⟨p,hm,hq⟩,hq.dst,?_,ht⟩
  apply le_of_mul_le_mul_right _ hq.pos
  linarith only [he,hk,hs,mul_le_mul_of_nonneg_left hq.big.le B.hv.le]

theorem can (B : Budget D d v) (h : Ready D d v t s) : Can D d v s := by
  obtain ⟨p,hp,hr⟩ := ascend B h
  obtain ⟨q,⟨p',hh,he⟩,hq⟩ := return_to_base B hr
  exact ⟨q,(ReflTransGen.trans hp hh).tail he,hq⟩

end Flow
end Sumsets.Spectra.Many
