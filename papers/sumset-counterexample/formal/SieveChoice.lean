module

public import SieveBudget

/-! One common prime and numerator for the two coordinates. -/

public section
noncomputable section
open Filter Set
open scoped Topology
namespace Sumsets.Sieve

variable {p : ℕ} {z r P κ ν l A B R F U G c t : ℝ}

theorem scales (h : z ∉ Obstruction r ν) (ht : r < t) (ht' : t < G)
    (hg : 0 < G) (hv : 0 < ν) : ∃ᶠ P in atTop, Miss z P (ν/G) t := by
  rcases le_or_gt (ν/G) 1 with hh|hh
  · exact Frequently.of_forall fun _ he => (hh.not_gt he).elim
  have hn : ¬Blocks z t (ν/G-1) := by
    intro he
    apply h
    refine ⟨t,ν/G-1,ht,sub_pos.mpr hh,?_,he⟩
    rw [add_sub_cancel,← mul_div_assoc,div_lt_iff₀ hg]
    nlinarith
  exact (not_eventually.mp hn).mono fun _ h _ => h

theorem choose_grid (h : z ∉ Obstruction r ν) (hs : Ready l A R F) (ho : Ready l B U G)
    (hl : 0 < l) (hl' : 2*l < 1) (hv : 1 ≤ ν) (hf : ν < F)
    (hr : 0 < r) (hg : r < G) (c : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ P : ℝ in atTop, ∃ (p : ℕ) (m : ℤ),
      P < p ∧ (p:ℝ) ≤ C*P ∧ m ∈ Grid p c l ∧
      m ∉ Risk p c l 0 R A P ν F ∧ m ∉ Risk p c l z U B P ν G := by
  obtain ⟨t,ht,ht'⟩ := exists_between hg
  have ht₀ := hr.trans ht
  obtain ⟨M,hM⟩ := budget hs hl hl' hv (by norm_num : (0:ℝ)<1) (by linarith) 0 c
  obtain ⟨N,hN⟩ := budget ho hl hl' hv ht₀ ht' z c
  refine ⟨4^(⌈M+N⌉₊+1),one_le_pow₀ (by norm_num),?_⟩
  have hm := scales h ht ht' (hr.trans hg) (zero_lt_one.trans_le hv)
  apply (hm.and_eventually (hM.and (hN.and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (1/l)))))).mono
  rintro P ⟨hP,⟨I,hi,hi'⟩,⟨J,hj,hj'⟩,h₁,h₂⟩
  obtain ⟨p,hp,hp',hu,hn⟩ := prime_avoid h₁ (hi.union hj)
  have ha := hi' p hp hp' (fun h => hn (Or.inl h))
    (fun he _ => ((div_lt_one (by linarith : 0 < F)).mpr hf).not_ge he.le)
  have hb := hj' p hp hp' (fun h => hn (Or.inr h)) hP
  have hg' := (div_lt_iff₀ hl).mp (h₂.trans_lt hp')
  obtain ⟨m,hh,hm⟩ := grid_escape (l := l) (c := c) (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (ha.union hb) (by linarith only [hg'])
  exact ⟨p,m,hp',hu,hh,not_or.mp hm⟩

@[expose] def Safe (x R L H : ℝ) : Prop :=
  ∀ (b : ℕ) (a : ℤ), L ≤ b → (b:ℝ) ≤ H → 1/(b:ℝ)^R < |x-(a:ℝ)/b|

@[expose] def Near (x v : ℝ) (n : ℕ) : Prop :=
  ∃ (p : ℕ) (m : ℤ), n ≤ p ∧ 1 < p ∧ |x-(m:ℝ)/p| < 1/(p:ℝ)^v

theorem safe_opposite {m : ℤ} {x : ℝ} (hm : m ∈ Grid p c l)
    (hn : m ∉ Risk p c l z U B P ν G) (hx : |x-(m:ℝ)/p| ≤ 1/P^ν) :
    Safe (z-x) U B (P^(ν/G)) := by
  intro b a hb hu
  by_contra! he
  apply hn
  refine ⟨hm,b,a,hb,hu,?_⟩
  rw [show z-((m:ℝ)/p+(a:ℝ)/b) = (z-x-a/b)+(x-m/p) by ring]
  exact (abs_add_le _ _).trans (add_le_add he hx)

theorem safe_source {m : ℤ} {x : ℝ} (hm : m ∈ Grid p c l)
    (hn : m ∉ Risk p c l 0 R A P ν F) (hx : |x-(m:ℝ)/p| ≤ 1/P^ν) :
    Safe x R A (P^(ν/F)) := by
  intro b a hb hu
  have he := safe_opposite hm hn hx b (-a) hb hu
  rw [Int.cast_neg,zero_sub,neg_div,← neg_sub',abs_neg] at he
  exact he

theorem force {v C : ℝ} (hc : 1 ≤ C) (hv : 0 < v) (he : v < ν) :
    ∀ᶠ P : ℝ in atTop, ∀ p : ℕ, P < p → (p:ℝ) ≤ C*P → 1/P^ν < 1/(p:ℝ)^v := by
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop (sub_pos.mpr he)).eventually
    (eventually_gt_atTop (C^v))] with P hp hh p hg hu
  have hp' := hp.trans hg
  refine one_div_lt_one_div_of_lt (by positivity)
    ((Real.rpow_le_rpow hp'.le hu hv.le).trans_lt ?_)
  rw [Real.mul_rpow (by linarith) hp.le]
  rw [Real.rpow_sub hp,lt_div_iff₀ (by positivity)] at hh
  exact hh

end Sumsets.Sieve
