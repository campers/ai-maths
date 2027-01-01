module

public import SpectrumState

/-! Positive slack permits uniform upward steps in the common ratio, without a continuity selection. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

namespace Flow
open Data Relation

theorem feasible (hp : Permit D d t) :
    ∃ l, t ≤ l ∧ (∀ i ∈ D.I, D.a i*l ≤ t-i ∨ D.a i = 0) ∧
      2-d*(1+t)+t-1 ≤ (2-d*(1+t))*l := by
  let J := {i ∈ D.I | 0 < D.a i}
  have hf : J.Finite := D.finite.sep _
  obtain ⟨i,hi,hm⟩ := hf.toFinset.exists_min_image (fun i => (t-i)/D.a i)
    ⟨_,hf.mem_toFinset.mpr (show D.x ∈ J from ⟨D.mem,D.ap⟩)⟩
  have h := hf.mem_toFinset.mp hi
  obtain ⟨hb,he⟩ := hp.2 i h.1 h.2
  refine ⟨(t-i)/D.a i,(le_div_iff₀ h.2).mpr (by linarith only [hb]),?_,?_⟩
  · intro j hj
    rcases (ann hj).eq_or_lt with hh|hh
    · exact Or.inr hh.symm
    left
    rw [mul_comm]
    exact (le_div_iff₀ hh).mp (hm j (hf.mem_toFinset.mpr ⟨hj,hh⟩))
  rw [Duo.criterion (sep h.1 h.2 hb) hp.tall] at he
  rw [← mul_div_assoc,le_div_iff₀ h.2]
  linarith only [he]

theorem travel (h : Ready D d v t s) :
    ∃ q, Hop D d v s q ∧ q.T = t ∧
      (q.S+d*(1+t)-2)*q.L ≤ v := by
  obtain ⟨l,hl,hf,hg⟩ := feasible h.ok
  have hc : Hop D d v s (after s t l) := by
    refine proceed h.stable h.ok.growth h.ok.1 hl h.pays (fun i hi => ?_)
    rcases hf i hi with he|he
    · exact he.trans (le_max_right _ _)
    exact le_max_of_le_left (by rw [he,zero_mul];exact he.ge.trans (h.stable.band i hi).1)
  refine ⟨_,hc,rfl,?_⟩
  have hp : (after s t l).S*l = s.S+t-1 := hc.cost
  change ((after s t l).S+d*(1+t)-2)*l ≤ v
  linarith only [h.pays,hg,hp]

theorem next (B : Budget D d v) (h : Ready D d v t s)
    (hl : t ≤ u) (hu : u ≤ D.W) (he : d*(u-t) ≤ v-v/D.growth) :
    ∃ q, Hop D d v s q ∧ q.T = t ∧ Ready D d v u q := by
  obtain ⟨q,hq,ht,hv⟩ := travel h
  have hp : q.S+d*(1+t)-2 ≤ v/D.growth := by
    apply (le_div_iff₀ hq.pos).mpr hv |>.trans
    exact div_le_div_of_nonneg_left B.hv.le (zero_lt_one.trans D.gt) (hq.lower.trans hq.len)
  exact ⟨q,hq,ht,hq.dst,h.ok.between B.test.1.1 B.hd hl hu,by linarith only [hp,he]⟩

theorem ascend (B : Budget D d v) (h : Ready D d v t s) :
    ∃ q, Goes D d v s q ∧ Ready D d v D.W q := by
  have hh := sub_pos.mpr (div_lt_self B.hv D.gt)
  have hw := add_pos_of_pos_of_nonneg one_pos B.hd
  let w := (v-v/D.growth)/(1+d)
  have hp : 0 < w := div_pos hh hw
  have hc : d*w ≤ v-v/D.growth := by
    have he : (1+d)*w = v-v/D.growth := mul_div_cancel₀ _ hw.ne'
    linarith only [he,hp]
  obtain ⟨k,hk⟩ := exists_nat_gt ((D.W-t)/w)
  suffices ∀ m : ℕ, D.W ≤ t+m*w → ∃ q, Goes D d v s q ∧ Ready D d v D.W q by
    exact this k (by linarith only [(div_lt_iff₀ hp).mp hk])
  clear hk k
  intro m
  induction m generalizing s t with
  | zero =>
    intro h₁
    have he : t = D.W := le_antisymm h.ok.1 (by simpa using h₁)
    subst t; exact ⟨s,ReflTransGen.refl,h⟩
  | succ m ih =>
    intro h₁
    push_cast at h₁
    let u := min (t+w) D.W
    have hl : t ≤ u := le_min (le_add_of_nonneg_right hp.le) h.ok.1
    have he : d*(u-t) ≤ v-v/D.growth := (mul_le_mul_of_nonneg_left
      (by linarith only [show u ≤ t+w from min_le_left _ _] : u-t ≤ w) B.hd).trans hc
    obtain ⟨p,hp',_,hu⟩ := next B h hl (min_le_right _ _) he
    have hh : D.W ≤ u+m*w := by
      unfold u
      rw [← min_add_add_right]
      exact le_min (by linarith only [h₁]) (le_add_of_nonneg_right (by positivity))
    obtain ⟨q,hq,hq'⟩ := ih hu hh
    exact ⟨q,ReflTransGen.head hp' hq,hq'⟩

end Flow
end Sumsets.Spectra.Many
