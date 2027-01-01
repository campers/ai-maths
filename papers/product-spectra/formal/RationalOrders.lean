module

public import SumsetQuestion

/-! Equivalence of the two ways of counting rational approximations at the supremum. -/

public section
open Filter Set
open scoped Topology
namespace Sumsets

theorem order_down {x r s : ℝ} (hs : s ∈ Orders x) (hr : r ≤ s) : r ∈ Orders x := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨b,hb,a,hne,ha⟩ := frequently_atTop.mp hs (max n 1)
  have h₁ : (1 : ℝ) ≤ b := by exact_mod_cast le_trans (le_max_right n 1) hb
  refine ⟨b, (le_max_left n 1).trans hb, a, hne, ha.trans_le ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le h₁ hr)

theorem order_of_exact {x s v : ℝ} (hx : x ∈ W s) (hv : v < s) : v ∈ Orders x := by
  obtain ⟨u,hu,lt,_⟩ := hx.2.exists_between hv
  exact order_down hu lt.le

theorem order_of_liouville {x : ℝ} (hx : Liouville x) (v : ℝ) : v ∈ Orders x := by
  obtain ⟨n,hn⟩ := exists_nat_gt v
  apply order_down (s := n) _ hn.le
  simpa only [Orders, mem_ofPred, Real.rpow_natCast] using hx.frequently_exists_num n

/-- Fractions within distance one of x with bounded reduced denominator form a finite set. -/
theorem finite_near (x : ℝ) (M : ℕ) :
    {q : ℚ | |x - (q : ℝ)| ≤ 1 ∧ q.den ≤ M}.Finite := by
  let row (b : ℕ) := (fun a : ℤ => (a : ℚ) / b) ''
    Icc ⌈(x-1)*b⌉ ⌊(x+1)*b⌋
  have hrow : ∀ b, (row b).Finite :=
    fun b => (finite_Icc _ _).image _
  refine ((finite_Iic M).biUnion (t := row) fun b _ => hrow b).subset ?_
  rintro q ⟨hq,hd⟩
  refine mem_iUnion₂.mpr ⟨q.den,hd,q.num,?_,q.num_div_den⟩
  have hpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, abs_le] at hq
  exact ⟨Int.ceil_le.mpr ((le_div_iff₀ hpos).mp (by linarith)),
    Int.le_floor.mpr ((div_le_iff₀ hpos).mp (by linarith))⟩

/-- Discard a possible exact rational solution, then lower the exponent to make the
inequality strict. The remaining denominators are unbounded. -/
theorem order_of_infinite {x u v : ℝ} (hu : 0 < u)
    (h : u ∈ RationalOrders x) (hv : v < u) : v ∈ Orders x := by
  have hi : {q : ℚ | |x - (q : ℝ)| ≤ 1 / (q.den : ℝ)^u}.Infinite := h
  have he : {q : ℚ | x = (q : ℝ)}.Finite := by
    apply Set.Subsingleton.finite
    intro p hp q hq
    exact Rat.cast_injective (α := ℝ) (Eq.trans (Eq.symm hp) hq)
  apply frequently_atTop.mpr
  intro n
  obtain ⟨q,hq,hn⟩ := (hi.sdiff he).exists_notMem_finite (finite_near x (max n 1))
  have h₁ : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hb : |x - (q : ℝ)| ≤ 1 := hq.1.trans
    (one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow h₁ hu.le) |>.trans_eq (one_div_one))
  have hg : max n 1 < q.den := lt_of_not_ge (fun hd => hn ⟨hb,hd⟩)
  have hs : 1 < (q.den : ℝ) := by exact_mod_cast (show 1 < q.den by omega)
  have hne : x ≠ (q : ℝ) := hq.2
  refine ⟨q.den, by omega, q.num, ?_, ?_⟩
  · rwa [← Rat.cast_def]
  · rw [← Rat.cast_def]
    exact lt_of_le_of_lt hq.1 (one_div_lt_one_div_of_lt (by positivity)
      (Real.rpow_lt_rpow_of_exponent_lt hs hv))

/-- An approximating sequence of positive order cannot be supported on finitely
many distinct nonexact values. Reducing a fraction only decreases its denominator. -/
theorem infinite_of_order {x u : ℝ} (hu : 0 < u) (h : u ∈ Orders x) :
    u ∈ RationalOrders x := by
  let S := {q : ℚ | |x - (q : ℝ)| ≤ 1 / (q.den : ℝ)^u}
  change S.Infinite
  intro hs
  have ht : Tendsto (fun b : ℕ => 1 / (b : ℝ)^u) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have hall : ∀ᶠ b : ℕ in atTop, ∀ q ∈ S, x ≠ (q : ℝ) → 1 / (b : ℝ)^u < |x - (q : ℝ)| := by
    apply hs.eventually_all.mpr
    intro q _
    by_cases he : x = (q : ℝ)
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    · exact (ht.eventually (eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr he)))).mono
        fun _ hl _ => hl
  obtain ⟨b,⟨a,hne,ha⟩,hall',hb⟩ :=
    (Frequently.and_eventually h (hall.and (eventually_gt_atTop 0))).exists
  let q := Rat.divInt a b
  have he : (q : ℝ) = (a : ℝ) / b := by simp only [q, Rat.cast_divInt, Int.cast_natCast]
  rw [← he] at ha hne
  have hd : q.den ≤ b := Nat.le_of_dvd hb (Int.natCast_dvd_natCast.mp (Rat.den_dvd a b))
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hq : q ∈ S :=
    ha.le.trans (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow hp.le (by exact_mod_cast hd) hu.le))
  exact (hall' q hq hne).not_ge ha.le

private theorem below_exact {x r v : ℝ} (hx : x ∈ Exact r) (hv : v < r) (h : 0 ≤ v) :
    v ∈ Orders x := by
  obtain ⟨u,hu,hv',_⟩ := IsLUB.exists_between hx hv
  exact order_of_infinite (h.trans_lt hv') hu hv'

theorem finite_agreement {r : ℝ} (hr : 2 ≤ r) : W r = Exact r := by
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro u hu
      by_contra! h
      obtain ⟨v,hv,hvu⟩ := exists_between h
      exact hv.not_ge (hx.2.1 (order_of_infinite (by linarith) hu hvu))
    · intro v hv
      by_contra! h
      obtain ⟨w,hw,hw'⟩ := exists_between (max_lt h (by linarith : (0 : ℝ) < r))
      exact (lt_of_le_of_lt (le_max_left _ _) hw).not_ge
        (hv (infinite_of_order ((le_max_right _ _).trans_lt hw) (order_of_exact hx hw')))
  · intro hx
    change IsLUB (RationalOrders x) r at hx
    have h : 3/2 ∈ Orders x := below_exact hx (by linarith) (by norm_num)
    have hl : LiouvilleWith (3/2) x := ⟨1,h⟩
    refine ⟨hl.irrational (by norm_num), ?_, ?_⟩
    · intro u hu
      by_contra! hg
      exact hg.not_ge (hx.1 (infinite_of_order (by linarith) hu))
    · intro v hv
      by_contra! hg
      obtain ⟨w,hw,hw'⟩ := exists_between (max_lt hg (by linarith : (0 : ℝ) < r))
      exact (lt_of_le_of_lt (le_max_left _ _) hw).not_ge
        (hv (below_exact hx hw' ((le_max_right _ _).trans hw.le)))

theorem infinite_agreement :
    {x : ℝ | Liouville x} = {x | ¬ BddAbove (RationalOrders x)} := by
  ext x
  constructor
  · rintro hx ⟨u,hu⟩
    obtain ⟨v,hv⟩ := exists_gt (max u 0)
    exact ((le_max_left _ _).trans_lt hv).not_ge
      (hu (infinite_of_order ((le_max_right _ _).trans_lt hv) (order_of_liouville hx _)))
  · intro hx n
    obtain ⟨u,hu,hn⟩ := not_bddAbove_iff.mp hx (n : ℝ)
    have he := order_of_infinite ((Nat.cast_nonneg n).trans_lt hn) hu hn
    obtain ⟨b,hb,a,hne,ha⟩ := frequently_atTop.mp he 2
    exact ⟨a,b,by omega,by simpa only [Int.cast_natCast] using hne,
      by simpa only [Int.cast_natCast, Real.rpow_natCast] using ha⟩

theorem unbounded_orders :
    {x : ℝ | Liouville x} = {x | ¬ BddAbove (Orders x)} := by
  ext x
  constructor
  · rintro hx ⟨u,hu⟩
    exact (lt_add_one u).not_ge (hu (order_of_liouville hx (u+1)))
  · intro hx
    apply Set.ext_iff.mp infinite_agreement x |>.mpr
    rintro ⟨b,hb⟩
    obtain ⟨u,hu,hn⟩ := not_bddAbove_iff.mp hx (max b 0)
    have hp := (le_max_right b 0).trans_lt hn
    exact ((le_max_left b 0).trans_lt hn).not_ge (hb (infinite_of_order hp hu))

theorem agreement : Agreement :=
  ⟨fun _ hr => finite_agreement hr, infinite_agreement, unbounded_orders⟩

end Sumsets
