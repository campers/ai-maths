module

public import ProductIteration
public import Farey

/-! Recover a positive proportion of distinct, separated rational centres. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

variable {P l c : ℝ} {d : ℕ}

/-- All possible representatives of one fraction are collinear. -/
@[expose] def copies (P : ℝ) (q : ℚ) : Set Candidate :=
  {i | P < i.1 ∧ (i.1:ℝ) ≤ 2*P ∧ (i.2:ℝ)/i.1 = (q:ℝ)}

theorem copy_count (hp : 0 < P) (q : ℚ) :
    Count (copies P q) (1 + 4*P/q.den) := by
  have h := slice_count (show 0 < 2*P by positivity) q 0
  rw [show 2*(2*P) = 4*P by ring] at h
  refine (count_image h (fun w => (w.2.toNat,w.1))).restrict ?_
  rintro ⟨p,m⟩ ⟨h₁,h₂,h₃⟩
  refine ⟨(m,(p:ℤ)),⟨?_,?_⟩,by simp⟩
  · change |((p:ℤ):ℝ)| ≤ 2*P
    simpa [abs_of_nonneg] using h₂
  change m*q.den-(p:ℤ)*q.num=0
  have hpp : (0:ℝ) < p := hp.trans h₁
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  change (m:ℝ)/p = (q:ℝ) at h₃
  rw [Rat.cast_def,div_eq_div_iff hpp.ne' hd.ne'] at h₃
  apply sub_eq_zero.mpr
  rw [mul_comm (p:ℤ)]
  exact_mod_cast h₃

@[expose] def line (c l : ℝ) (d : ℕ) : Set ℚ :=
  {q | |(q:ℝ)-c| ≤ l ∧ q.den = d}

theorem line_count (hd : 0 < (d:ℝ)) (hl : 0 < l) :
    Count (line c l d) (1+2*l*d) := by
  refine (count_image (grid_count hd c hl.le) (fun m => Rat.divInt m d)).restrict ?_
  rintro q ⟨hq,rfl⟩
  exact ⟨q.num,by simpa [Grid,Rat.cast_def] using hq,by simp⟩

@[expose] def row (P c l : ℝ) (d : ℕ) : Set Candidate :=
  ⋃ q ∈ line c l d, copies P q

theorem row_bound (hp : 0 < P) (hl : 0 < l) (hd : 1 ≤ (d:ℝ)) :
    Count (row P c l d) ((1+2*l*d)*(1+4*P/d)) := by
  refine (line_count (c := c) (zero_lt_one.trans_le hd) hl).bundle
    (by positivity : (0:ℝ) ≤ 1+4*P/d) ?_
  intro q hq
  rw [← hq.2]
  exact copy_count hp q


private theorem indices {X : ℝ} (hx : 0 ≤ X) :
    Count {m : ℕ | 1 ≤ (m:ℝ) ∧ (m:ℝ) ≤ X} X := by
  refine ⟨Finset.Icc 1 ⌊X⌋₊,?_,?_⟩
  · rintro m ⟨h₁,h₂⟩
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁,(Nat.le_floor_iff hx).mpr h₂⟩
  simpa using Nat.floor_le hx

/-- For d below 1/l, pay for at most three numerators per denominator.
For the others the factor d in the count cancels the lift denominator. -/
theorem short_rows (hl : 0 < l) (hp : 2 ≤ P) (hP : 1024/l^2 ≤ P) :
    Count (⋃ d : ℕ, ⋃ (_ : 1 ≤ (d:ℝ) ∧ (d:ℝ) ≤ P/1024), row P c l d) (l*P^2/32) := by
  have hp' : 0 < P := by linarith
  let A := {d : ℕ | 1 ≤ (d:ℝ) ∧ (d:ℝ) ≤ P/1024}
  have h₁ : Count (⋃ d ∈ A ∩ {d : ℕ | (d:ℝ) ≤ 1/l}, row P c l d) (1/l*(15*P)) := by
    have ha := (indices (by positivity : 0 ≤ 1/l)).restrict
      (show A ∩ {d : ℕ | (d:ℝ) ≤ 1/l} ⊆ _ from fun _ h => ⟨h.1.1,h.2⟩)
    refine ha.bundle (by positivity : (0:ℝ) ≤ 15*P) ?_
    rintro d ⟨⟨hd,_⟩,h⟩
    replace h := (le_div_iff₀ hl).mp (show (d:ℝ) ≤ 1/l from h)
    have hm := div_le_self (by positivity : (0:ℝ) ≤ 4*P) hd
    refine (row_bound hp' hl hd).up ?_
    nlinarith only [mul_le_mul (show 1+2*l*d ≤ 3 by linarith)
      (show 1+4*P/d ≤ 5*P by linarith) (by positivity) (by norm_num)]
  have h₂ : Count (⋃ d ∈ A ∩ {d : ℕ | 1/l ≤ (d:ℝ)}, row P c l d) (P/1024*(15*l*P)) := by
    have ha := (indices (by positivity : 0 ≤ P/1024)).restrict
      (show A ∩ {d : ℕ | 1/l ≤ (d:ℝ)} ⊆ _ from fun _ h => h.1)
    refine ha.bundle (by positivity : (0:ℝ) ≤ 15*l*P) ?_
    rintro d ⟨⟨hd,hh⟩,h⟩
    replace h := (div_le_iff₀ hl).mp (show 1/l ≤ (d:ℝ) from h)
    have hd' := zero_lt_one.trans_le hd
    have hg : 1+4*P/d ≤ 5*P/d := by
      rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ hd']
      linarith
    refine (row_bound hp' hl hd).up ?_
    apply (mul_le_mul (show 1+2*l*d ≤ 3*l*d by linarith) hg (by positivity) (by positivity)).trans
    field_simp
    norm_num
  apply ((h₁.union h₂).restrict ?_).up
  · rw [div_mul_eq_mul_div,div_add',div_le_iff₀ (by positivity)] <;>
      nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hP) hp'.le]
  intro i hi
  obtain ⟨d,hd,h⟩ := mem_iUnion₂.mp hi
  rcases le_total (d:ℝ) (1/l) with hd'|hd'
  · exact Or.inl (mem_iUnion₂.mpr ⟨d,⟨hd,hd'⟩,h⟩)
  exact Or.inr (mem_iUnion₂.mpr ⟨d,⟨hd,hd'⟩,h⟩)

theorem many {A : Set Candidate} (hl : 0 < l) (hp : 2 ≤ P) (hg : 1 ≤ l*P)
    (hP : 1024/l^2 ≤ P) (h : Count A (l*P^2/8)) :
    ∃ s : Finset ℚ, l*P^2/65536 < s.card ∧
      ∀ q ∈ s, ∃ i ∈ Region P c l, i ∉ A ∧ (i.2:ℝ)/i.1 = (q:ℝ) := by
  let T := {q : ℚ | P/1024 < (q.den:ℝ) ∧
    ∃ i ∈ Region P c l, i ∉ A ∧ (i.2:ℝ)/i.1 = (q:ℝ)}
  have hp' : 0 < P := by linarith
  have hn : ¬ Count T (l*P^2/65536) := by
    intro ht
    have h₁ : Count (⋃ q ∈ T, copies P q) (l*P^2/65536 * 4097) := by
      refine ht.bundle (by norm_num : (0:ℝ) ≤ 4097) ?_
      intro q hq
      have hden := hq.1
      have hg' : 4*P/(q.den:ℝ) ≤ 4096 :=
        (div_le_iff₀ (by positivity : 0 < (q.den:ℝ))).mpr (by linarith)
      exact (copy_count hp' q).up (by linarith)
    have hh := h.union ((short_rows (c := c) hl hp hP).union h₁)
    apply cannot_cover (c := c) hp hl hg
    apply (hh.up (show _ ≤ l*P^2/4 by linarith [show 0 < l*P^2 by positivity])).restrict
    intro i hi
    by_cases ha : i ∈ A
    · exact Or.inl ha
    right
    let q := Rat.divInt i.2 i.1
    have hq : (i.2:ℝ)/i.1 = (q:ℝ) := by simp only [q,Rat.cast_divInt,Int.cast_natCast]
    have hc : i ∈ copies P q := ⟨hi.1,hi.2.1,hq⟩
    rcases le_or_gt (q.den:ℝ) (P/1024) with hd | hd
    · have H : |(q:ℝ)-c| ≤ l := by rw [← hq];exact hi.2.2
      exact Or.inl (mem_iUnion₂.mpr ⟨q.den,⟨by exact_mod_cast q.den_pos,hd⟩,
        mem_iUnion₂.mpr ⟨q,⟨H,rfl⟩,hc⟩⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨q,⟨hd,i,hi,ha,hq⟩,hc⟩)
  rcases T.finite_or_infinite with hf|hf
  · exact ⟨hf.toFinset,not_le.mp (fun hh => hn ⟨hf.toFinset,hf.coe_toFinset.symm.subset,hh⟩),
      fun _ hq => (hf.mem_toFinset.mp hq).2⟩
  obtain ⟨n,hn'⟩ := exists_nat_gt (l*P^2/65536)
  obtain ⟨s,hs,rfl⟩ := hf.exists_subset_card_eq n
  exact ⟨s,hn',fun _ hq => (hs hq).2⟩

variable {z D R U L M F G r ν : ℝ}

theorem rich (h : z ∉ Obstruction r ν) (hz : Control z D) (hl : 0 < l)
    (hc : 2*l < |c|) (hs : Paid D l R L) (ho : Paid D (|z| *l) U M)
    (hv : 1 ≤ ν) (hr : 0 < r) (hf : 2 < F) (hf' : ν < F) (hf₁ : F < R)
    (hg : 2 < G) (hg' : r < G) (hg₁ : G < U) :
    ∃ᶠ P : ℝ in atTop, ∃ s : Finset ℚ, l*P^2/65536 < s.card ∧
      ∀ q ∈ s, ∃ i ∈ Region P c l, i ∉ Risk 1 P c l R L ν F ∧ i ∉ Risk z P c l U M ν G ∧
        (i.2:ℝ)/i.1 = (q:ℝ) := by
  obtain ⟨t₁,ht₁,ht₁'⟩ := exists_between hf'
  obtain ⟨t₂,ht₂,ht₂'⟩ := exists_between ht₁'
  obtain ⟨t₃,ht₃,ht₃'⟩ := exists_between hg'
  obtain ⟨t₄,ht₄,ht₄'⟩ := exists_between ht₃'
  have hν := zero_lt_one.trans_le hv
  have h₁ := risk_budget hz.id hl hc (by simpa using hs : Paid D (|(1:ℝ)| *l) R L)
    hv hf hf₁ (hν.trans ht₁) ht₂ ht₂'
  have h₂ := risk_budget hz hl hc ho hv hg hg₁ (hr.trans ht₃) ht₄ ht₄'
  have hh := scales h ht₃ ht₄ (hr.trans (ht₃.trans ht₄)) hν
  apply (hh.and_eventually (h₁.and (h₂.and
    ((eventually_ge_atTop 2).and ((eventually_ge_atTop (1/l)).and
      (eventually_ge_atTop (1024/l^2))))))).mono
  rintro P ⟨hm,h₁',h₂',hP,hP',hP''⟩
  have hm' : Miss 1 P (ν/t₂) t₁ := by
    intro hg
    have := (div_lt_one (by linarith : 0 < t₂)).mpr (ht₁.trans ht₂)
    exact (hg.not_ge this.le).elim
  have h₃ := (h₁' hm').union (h₂' hm)
  rw [show l*P^2/16+l*P^2/16=l*P^2/8 by ring] at h₃
  obtain ⟨s,hg,hs⟩ := many (c := c) hl hP (by rw [mul_comm];exact (div_le_iff₀ hl).mp hP') hP'' h₃
  refine ⟨s,hg,?_⟩
  intro q hq
  obtain ⟨i,hi,hi',he⟩ := hs q hq
  exact ⟨i,hi,(not_or.mp hi').1,(not_or.mp hi').2,he⟩

end Sumsets.MulGrid
