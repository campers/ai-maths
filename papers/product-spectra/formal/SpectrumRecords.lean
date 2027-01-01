module

public import SpectrumThin

/-! Strict improvements of the weighted error, ordered by reduced denominator. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Record
open Sumsets.Back Sumsets.MulGrid Sumsets.Spectra.Cut Sumsets.Spectra.History

variable {z x y a b d l X A W : ℝ} {p : ℕ → ℚ} {q r : ℚ} {Y T L S U : ℕ → ℝ}

@[expose] def loss (z x : ℝ) (q : ℚ) : ℝ := |z-(q:ℝ)| * Q q^(1+x)

theorem loss_pos (hz : Irrational z) (x : ℝ) (q : ℚ) : 0 < loss z x q :=
  mul_pos (abs_pos.mpr (sub_ne_zero.mpr (hz.ne_rat q))) (Real.rpow_pos_of_pos (pos q) _)

theorem link_iff :
    Link z (1+x) d X q ↔ Q q < X ∧ loss z x q ≤ 1/X^d := by
  have hq : 0 < Q q := pos q
  unfold Link loss
  rw [← le_div_iff₀ (by positivity : 0 < Q q^(1+x)),div_div]

theorem below_order (hz : Irrational z) (hx : 1 ≤ x) (hd : 0 ≤ d)
    (ha : d < f z x) : ∃ b > d, Linked z (1+x) b := by
  obtain ⟨w,hw,hw',_⟩ := (uniform_lub hz (by linarith : 2 ≤ 1+x)).1.exists_between ha
  rcases hw with rfl|⟨_,he⟩
  · exact (hd.not_gt hw').elim
  exact ⟨w,hw',he⟩

theorem found (hd : 0 < d) (h : Linked z (1+x) d) (ha : 0 < A) :
    ∃ q : ℚ, loss z x q < A := by
  obtain ⟨X,⟨q,hq⟩,_,he⟩ := (h.and ((eventually_gt_atTop 0).and
    (((tendsto_rpow_atTop hd).const_div_atTop 1).eventually (eventually_lt_nhds ha)))).exists
  exact ⟨q,(link_iff.mp hq).2.trans_lt he⟩

@[expose] def Best (z x : ℝ) (q : ℚ) :=
  ∀ r : ℚ, Q r ≤ Q q → loss z x q ≤ loss z x r

theorem improve (hx : 1 ≤ x) (hd : 0 < d) (h : Linked z (1+x) d) (ha : 0 < A)
    (ha' : A ≤ 1) : ∃ q, loss z x q < A ∧ Best z x q ∧
      ∀ r : ℚ, Q r < Q q → A ≤ loss z x r := by
  classical
  have hh : ∃ n, ∃ q : ℚ, q.den = n ∧ loss z x q < A := by
    obtain ⟨q,hq⟩ := found hd h ha
    exact ⟨_,q,rfl,hq⟩
  let k := Nat.find hh
  let F := {q : ℚ | q.den = k ∧ loss z x q < A}
  have hF : F.Finite := by
    apply (finite_near z k).subset
    rintro q ⟨he,hq⟩
    refine ⟨le_trans ?_ (hq.le.trans ha'),he.le⟩
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow (den q) (by linarith))
  obtain ⟨q,⟨he,hq⟩,hm⟩ := Set.exists_min_image F (loss z x) hF (Nat.find_spec hh)
  have hl (r : ℚ) (hr : loss z x r < A) : k ≤ r.den := Nat.find_min' hh ⟨r,rfl,hr⟩
  refine ⟨q,hq,?_,?_⟩
  · intro r hr
    rcases le_or_gt A (loss z x r) with h₀|h₀
    · exact hq.le.trans h₀
    have hr' : r.den ≤ q.den := Nat.cast_le.mp hr
    exact hm r ⟨le_antisymm (hr'.trans he.le) (hl r h₀),h₀⟩
  intro r hr
  by_contra! h₀
  exact (Nat.cast_lt.mp hr).not_ge (he.le.trans (hl r h₀))

structure Run (z x : ℝ) (p : ℕ → ℚ) : Prop where
  irr : Irrational z
  arg : 1 ≤ x
  big : 1 < Q (p 0)
  mono : StrictMono fun i => Q (p i)
  min : ∀ i, ∀ q : ℚ, Q q < Q (p (i+1)) → loss z x (p i) ≤ loss z x q

theorem run_above (hz : Irrational z) (hx : 1 ≤ x) (hd : 0 < d) (h : Linked z (1+x) d)
    (M : ℝ) : ∃ p, Run z x p ∧ M < Q (p 0) := by
  obtain ⟨X,hX,hL⟩ := ((eventually_gt_atTop (max 1 M)).and
    (large (by linarith : 0 ≤ 1+x) hd hz (max 1 M))).exists
  have h₁ := (le_max_left _ _).trans_lt hX
  have hp := zero_lt_one.trans h₁
  obtain ⟨q,hq,hq',_⟩ := improve hx hd h (show 0 < 1/X^d by positivity)
    (div_le_self zero_le_one (Real.one_le_rpow h₁.le hd.le))
  have hg : max 1 M < Q q := by
    by_cases he : Q q < X
    · exact hL q (link_iff.mpr ⟨he,hq.le⟩)
    exact hX.trans_le (le_of_not_gt he)
  let V := {q : ℚ // loss z x q ≤ 1 ∧ Best z x q}
  have more (r : V) : ∃ b : V, Q r.val < Q b.val ∧
      ∀ q : ℚ, Q q < Q b.val → loss z x r.val ≤ loss z x q := by
    obtain ⟨s,hs,hs',he⟩ := improve hx hd h (loss_pos hz x r.val) r.prop.1
    exact ⟨⟨s,hs.le.trans r.prop.1,hs'⟩,lt_of_not_ge (fun hh => hs.not_ge (r.prop.2 s hh)),he⟩
  choose next hnext using more
  let f : ℕ → V := Nat.rec ⟨q,hq.le.trans (div_le_self zero_le_one
    (Real.one_le_rpow h₁.le hd.le)),hq'⟩ (fun _ v => next v)
  exact ⟨fun i => (f i).val,⟨hz,hx,(le_max_left _ _).trans_lt hg,
    strictMono_nat_of_lt_succ (fun i => (hnext (f i)).1),fun i => (hnext (f i)).2⟩,
    (le_max_right _ _).trans_lt hg⟩

end Sumsets.Spectra.Record
