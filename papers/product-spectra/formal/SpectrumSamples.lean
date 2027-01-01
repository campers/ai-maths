module

public import SpectrumListBasic
public import SpectrumIdentity

/-! Centre a sequence of near-optimal records at late visits to one row. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

/-- To pass through equality we are free to choose new records as the rate tends up to d. -/
theorem approximate (h : D.AtLeast d) (hv : 0 < v) :
    ∃ T L S e, Template D.W D.I D.a T L S ∧ Low (rate T S) e ∧
      (∀ b : ℝ, 0 ≤ b → b < D.a D.x → ∀ᶠ i in atTop, D.x+b*L i ≤ T i) ∧ d-v < e := by
  rcases lt_or_ge (d-v) 0 with hn|hn
  · obtain ⟨z,hz⟩ := h.1
    obtain ⟨_,T,L,S,e,_,ht,he,hc⟩ := Record.extract D.first hz
    exact ⟨T,L,S,e,ht,he,hc,hn.trans (local_lower _ _ _ ⟨_,D.mem,D.ap⟩ e ⟨_,_,_,ht,he⟩).1⟩
  by_contra! hf
  have hm := upper_from_records (A:=ENNReal.ofReal (d-v)) D.first fun T L S e ht he hc =>
    ENNReal.ofReal_le_ofReal (hf _ _ _ _ ht he hc)
  exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hn,hv] : 0 < d)).mpr
    (sub_lt_self d hv)).not_ge (h.2.trans hm)

structure Sample (D : Data) (d j v : ℝ) (N : ℕ) where
  T : ℤ → ℝ
  L : ℤ → ℝ
  S : ℤ → ℝ
  U : ℝ → ℤ → ℝ
  range : ∀ k, -(N:ℤ) ≤ k → 1 ≤ T k ∧ T k ≤ L k ∧ T k ≤ D.W+v
  main : ∀ k, -(N:ℤ) ≤ k → D.x+(D.a D.x-v)*L k ≤ T k
  cost : ∀ k, -(N:ℤ) ≤ k → S k ∈ Icc (0:ℝ) 1 ∧ S (k+1)*L k = S k + T k - 1
  budget : ∀ k, -(N:ℤ) ≤ k → S k + (d-v)*(1+T k) ≤ 2
  scores : ∀ i ∈ D.I, ∀ k, -(N:ℤ) ≤ k → U i k ∈ Icc (D.a i-v) 1 ∧
    U i (k+1)*L k = max (U i k) (T k-i)
  centre : U j 0 ≤ D.a j+v

theorem sampling (h : D.AtLeast d) (hj : j ∈ D.I) (hv : 0 < v) (N : ℕ) :
    Nonempty (Sample D d j v N) := by
  obtain ⟨T,L,S,e,ht,he,hc,hr⟩ := approximate h hv
  obtain ⟨l,M,r⟩ := ht.control ⟨_,D.mem,D.ap⟩
  have hh : ∀ i ∈ D.I, ∃ U, Scores T L U i ∧ Low U (D.a i) :=
    fun i hi => (ht.prescribe.2.2 i hi).2
  choose! U hu hf using hh
  have ha : ∀ᶠ n in atTop, ∀ i ∈ D.I, D.a i-v ≤ U i n :=
    D.finite.eventually_all.mpr fun i hi => (hf i hi).1 _ (sub_lt_self _ hv)
  have hb := hc (max 0 (D.a D.x-v)) (le_max_left _ _)
    (max_lt D.ap (sub_lt_self _ hv))
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((ht.2.1.1 _ (lt_add_of_pos_right _ hv)).and (hb.and ((he.1 _ hr).and ha)))
  obtain ⟨p,hp,hl⟩ := ((hf j hj).2 _ (lt_add_of_pos_right _ hv) |>.and_eventually
    (eventually_ge_atTop (m+N))).exists
  let idx (k : ℤ) := ((p:ℤ)+k).toNat
  have hi (k : ℤ) (hk : -(N:ℤ) ≤ k) : m ≤ idx k ∧ idx (k+1) = idx k + 1 := by
    unfold idx
    omega
  refine ⟨⟨T ∘ idx,L ∘ idx,S ∘ idx,fun i => U i ∘ idx,?_,?_,?_,?_,?_,?_⟩⟩
  · intro k hk
    exact ⟨(r.low _).le,(r.2 _).2.1,(hm _ (hi k hk).1).1⟩
  · intro k hk
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (r.pos _).le) _).trans (hm _ (hi k hk).1).2.1
  · intro k hk
    simp only [Function.comp_apply,(hi k hk).2]
    exact ⟨ht.2.2.2.2.1.bounds r _,ht.2.2.2.2.1.2 _⟩
  · intro k hk
    have hs := (le_div_iff₀ (show 0 < 1+T (idx k) by linarith only [r.low (idx k)])).mp
      (hm _ (hi k hk).1).2.2.1
    simp only [Function.comp_apply]
    linarith only [hs]
  · intro i hI k hk
    simp only [Function.comp_apply,(hi k hk).2]
    exact ⟨⟨(hm _ (hi k hk).1).2.2.2 i hI,((hu i hI).bounds r (Data.one hI) _).2⟩,(hu i hI).2 _⟩
  · simpa [idx] using hp.le

end Sumsets.Spectra.Many
