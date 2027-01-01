module

public import SpectrumFan

/-! Keep a uniform proportion of the rational children, sorted by centre. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Back Sumsets.Node Sumsets.MulGrid

variable {a X Y R B η z u v : ℝ} {q : ℚ} {c e : Node}

structure Family (c : Node) (T L D : ℝ) where
  N : ℕ
  nodes : Fin N → Node
  sorted : StrictMono fun i => (nodes i).x
  step : ∀ i, Leg c (nodes i) T L D
  wide : ∀ i, D*c.Q^L ≤ 16*(nodes i).Q
  count : (D*c.Q^L)^2/(131072*c.Q^(T+1)) ≤ (N:ℝ)

theorem window_family (t : Window) (p : Node) :
    Nonempty (Family p (t.w-1) t.θ (4096*t.A)) := by
  classical
  have hp := p.positive
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t.R p) (by norm_num : (1:ℝ) < 2)
  obtain ⟨bad,hbad,hcost⟩ := (reject_count (a:=p.x) (by positivity) (by positivity)
    (width t p) (scale t p) n).size
  let s := t.centres p \ bad
  let f := s.orderEmbOfFin rfl
  have hkeep (i : Fin s.card) := Finset.mem_sdiff.mp (s.orderEmbOfFin_mem rfl i)
  have he (i : Fin s.card) : ∃ j : t.Choice p, (p.jump j).x = f i := by
    have hf : f i ∈ Set.range ((t.centres p).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact (hkeep i).1
    obtain ⟨k,hk⟩ := hf
    exact hk ▸ t.exists_choice p k
  choose j hj using he
  refine ⟨⟨s.card, fun i => p.jump (j i), ?_, ?_, ?_, ?_⟩⟩
  · simp only [hj]
    exact f.strictMono
  · intro i
    refine leg t p hn.le (t.grow p (j i)) (t.cap p (j i)) (t.step p (j i)) ?_
    rw [hj,← hbad]
    exact (hkeep i).2
  · intro i
    linarith only [t.grow p (j i)]
  · rw [sub_add_cancel]
    have hd : (t.N p:ℝ) ≤ (s.card:ℝ) + bad.card := by
      have ht := Finset.card_le_card (Finset.inter_subset_right
        (s₁:=t.centres p) (s₂:=bad))
      have h := Finset.card_sdiff_add_card_inter (t.centres p) bad
      exact_mod_cast (show (t.centres p).card ≤ s.card + bad.card by unfold s; omega)
    change (t.R p)^2/(131072*p.Q^t.w) ≤ _
    have hr : (t.R p)^2/(65536*p.Q^t.w) = 2*((t.R p)^2/(131072*p.Q^t.w)) := by ring
    linarith only [hr,hd,total t p,hcost]

theorem families {l M η : ℝ} (hl : 1 < l) (hm : l ≤ M) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ 262144 ≤ D^η ∧ ∀ T L : ℝ, l ≤ T → T ≤ L → L ≤ M →
      ∀ c : Node, Nonempty (Family c T L D) := by
  obtain ⟨t,hw,ht,_⟩ := Window.existence (w:=l+1) (θ:=M) (by linarith) (by linarith)
  obtain ⟨A,hA,hB,hC⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 262144)).and
    ((tendsto_rpow_atTop (sub_pos.mpr t.high)).eventually (eventually_ge_atTop (4096^t.b))))).exists
  have ha := zero_lt_one.trans_le hA
  rw [Real.rpow_sub ha,Real.rpow_two,le_div_iff₀ (by positivity),
    ← Real.mul_rpow (by norm_num) ha.le] at hC
  have hD : 1 ≤ 4096*A := by linarith
  refine ⟨_,hD,hB.trans (Real.rpow_le_rpow ha.le (by linarith) hη.le),?_⟩
  intro T L hT hL hM c
  have hp : 0 < L-1 := by linarith
  let b := (2*L-(T+1))/(L-1)
  have hb : b ≤ t.b := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [t.bal,hw,ht,hT,mul_nonneg (sub_nonneg.mpr t.high.le) (sub_nonneg.mpr hM),
      congrArg (fun s : ℝ => t.b*(s-1)) ht]
  let w : Window := ⟨T+1,L,b,A,by linarith,by linarith,div_mul_cancel₀ _ hp.ne',
    hA,(Real.rpow_le_rpow_of_exponent_le hD hb).trans hC⟩
  have h : w.w-1 = T := add_sub_cancel_right T 1
  have hs := window_family w c
  rw [h] at hs
  exact hs

end Sumsets.Spectra.Cut
