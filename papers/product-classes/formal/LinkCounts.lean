module

public import CountBounds

/-! Comparing a reduced approximant with one at a smaller denominator. -/

public section
noncomputable section
open Set Filter
namespace Sumsets.Back

@[expose] def Link (z r d X : ℝ) (b : ℚ) : Prop :=
  (b.den : ℝ) < X ∧ |z-(b : ℝ)| ≤ 1/(X^d * (b.den : ℝ)^r)

@[expose] def Linked (z r d : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ b : ℚ, Link z r d X b

@[expose] def Band (Z : Set ℝ) (X : ℝ) : Set ℝ :=
  {x | ∃ z ∈ Z, ∃ q : ℚ, x = (q : ℝ) ∧ X ≤ q.den ∧ (q.den : ℝ) < 2*X ∧
    |z-x| ≤ 1/(4*(q.den : ℝ)^2)}

variable {r d X z M : ℝ} {q b : ℚ} {Z : Set ℝ}

theorem den (b : ℚ) : 1 ≤ (b.den : ℝ) := by exact_mod_cast b.den_pos

theorem pos (b : ℚ) : 0 < (b.den : ℝ) := zero_lt_one.trans_le (den b)

theorem rep (q : ℚ) : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q

theorem band_trivial (hX : 1 ≤ X) (hM : 1 ≤ M) (hZ : ∀ z ∈ Z, |z| ≤ M) :
    Count (Band Z X) ((1+16*M)*X^(2:ℝ)) := by
  have hm : 0 < M := by linarith
  have hx : 0 < X := by linarith
  refine ((Count.centres 0 (L := 2*X) (inv_pos.mpr hm)).restrict ?_).up ?_
  · rintro x ⟨z,hz,q,hq,_,hu,he⟩
    refine ⟨?_,q.num,q.den,q.den_pos,hu.le,hq.trans (rep q)⟩
    have ht : 1/(4*(q.den : ℝ)^2) ≤ 1 := by
      have := den q
      exact div_le_self zero_le_one (by nlinarith)
    rw [sub_zero,div_inv_eq_mul]
    rw [abs_sub_comm] at he
    linarith only [hM,he.trans ht,hZ z hz,abs_sub_le x z 0,
      sub_zero x,sub_zero z,show |x-0| = |x| by simp,show |z-0| = |z| by simp]
  · rw [div_inv_eq_mul,Real.rpow_two]
    nlinarith only [show 1 ≤ X^2 by nlinarith]

theorem close (hX : 4 ≤ X^d) (hr : 2 ≤ r) (hl : Link z r d X b) :
    |z-(b : ℝ)| ≤ 1/(4*(b.den : ℝ)^2) := by
  have hb := pos b
  apply hl.2.trans (one_div_le_one_div_of_le (by positivity) ?_)
  gcongr
  simpa using Real.rpow_le_rpow_of_exponent_le (den b) hr

theorem dist_gap (hl : Link z r d X b) (hq : X ≤ (q.den : ℝ)) :
    1/((q.den : ℝ)*b.den) ≤ |(q : ℝ)-(b : ℝ)| := by
  have hn : (q : ℝ) ≠ (b : ℝ) := by
    intro he
    cases Rat.cast_injective he
    exact (not_lt_of_ge hq) hl.1
  rw [rep q,rep b] at hn ⊢
  exact Cover.gap (pos q) (pos b) hn

theorem parent (hl : Link z r d X b) (hq : X ≤ (q.den : ℝ))
    (he : |z-(q : ℝ)| ≤ 1/(4*(q.den : ℝ)^2)) :
    1/(2*(q.den : ℝ)*b.den) ≤ |z-(b : ℝ)| ∧
      |(q : ℝ)-(b : ℝ)| ≤ 2/(X^d*(b.den : ℝ)^r) := by
  have h₁ := dist_gap hl hq
  have h₂ := abs_sub_le (q : ℝ) z (b : ℝ)
  rw [abs_sub_comm _ z] at h₂
  have h₃ : 1/(4*(q.den : ℝ)^2) ≤ 1/(2*(q.den : ℝ)*b.den) := by
    have hq' := pos q
    have hb' := pos b
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hl.1.trans_le hq,hq']
  have h₄ : 1/((q.den : ℝ)*b.den) = 2 * (1/(2*(q.den : ℝ)*b.den)) := by ring
  have h₅ := he.trans h₃
  constructor
  · linarith only [h₁,h₂,h₄,h₅]
  · rw [show (2:ℝ) / (X^d*(b.den : ℝ)^r) = 2*(1/(X^d*(b.den : ℝ)^r)) by ring]
    linarith only [hl.2,h₁,h₂,h₄,h₅]

def Zone (r d X B u : ℝ) : Set ℝ :=
  {x | x ∈ Cover.Centres u (X^d*B^r) (2*X) ∧ 1/(4*X^2) ≤ |x-u|}

theorem zone_count {B u : ℝ} (hx : 0 < X) (hb : 0 < B) :
    Count (Zone r d X B u) (24*X^2/(X^d*B^r)) := by
  have h : 0 < X^d*B^r := by positivity
  rcases (Zone r d X B u).eq_empty_or_nonempty with he|⟨x,hx'⟩
  · rw [he]
    exact Count.empty (by positivity)
  have h₁ := (div_le_div_iff₀ (by positivity) h).mp (hx'.2.trans hx'.1.1)
  refine ((Count.centres u (L := 2*X) h).restrict (t := Zone r d X B u) (fun _ hx => hx.1)).up ?_
  field_simp
  linarith only [h₁]

theorem parent_zone {B : ℝ} (hb : 0 < B) (hr : 2 ≤ r) (hl : Link z r d X b)
    (hB : B ≤ b.den) (hq : X ≤ (q.den : ℝ)) (hu : (q.den : ℝ) < 2*X)
    (he : |z-(q : ℝ)| ≤ 1/(4*(q.den : ℝ)^2)) :
    (q : ℝ) ∈ Zone r d X B (b : ℝ) := by
  have hx := (pos b).trans hl.1
  refine ⟨⟨(parent hl hq he).2.trans ?_,q.num,q.den,q.den_pos,hu.le,rep q⟩,
    le_trans ?_ (dist_gap hl hq)⟩
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hB (by linarith)) (by positivity))
  · apply one_div_le_one_div_of_le (mul_pos (pos q) (pos b))
    rw [show 4*X^2 = 2*X*(2*X) by ring]
    exact mul_le_mul hu.le (by linarith [hl.1]) (pos b).le (by positivity)

theorem weight {B C α δ : ℝ} (hx : 0 < X) (hb : 0 < B) (hc : 0 ≤ C)
    (ha : α ≤ r) (hB : X^δ ≤ 2*B) :
    C * B^α * (24*X^2/(X^d*B^r)) ≤
    C * (24*2^(r-α)) * X^(2-d+δ*(α-r)) := by
  have hm := Real.rpow_le_rpow_of_nonpos (by positivity) hB (sub_nonpos.mpr ha)
  rw [Real.mul_rpow (by norm_num) hb.le] at hm
  have hn : B^(α-r) ≤ 2^(r-α)*(X^δ)^(α-r) := by
    rw [← neg_sub r, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_mul_le_iff₀
      (by positivity : (0:ℝ) < (2:ℝ)^(r-α))] at hm
    simpa only [neg_sub] using hm
  calc
    _ = C * (24*X^(2-d))*B^(α-r) := by
      rw [Real.rpow_sub hx, Real.rpow_two, Real.rpow_sub hb]
      ring
    _ ≤ C * (24*X^(2-d))*(2^(r-α)*(X^δ)^(α-r)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by rw [Real.rpow_add hx,Real.rpow_mul hx.le δ]; ring

def Group (Z : Set ℝ) (r d δ X B : ℝ) : Set ℝ :=
  if X^δ ≤ 2*B then ⋃ u ∈ Band Z B, Zone r d X B u else ∅

theorem group_count {B C α δ : ℝ} (hx : 0 < X) (hb : 0 < B) (hc : 0 ≤ C)
    (ha : α ≤ r) (h : Count (Band Z B) (C*B^α)) :
    Count (Group Z r d δ X B) (C * (24*2^(r-α)) * X^(2-d+δ*(α-r))) := by
  unfold Group
  split
  next hB =>
    exact (h.bundle (by positivity : 0 ≤ 24*X^2/(X^d*B^r))
      (G := Zone r d X B) (fun _ _ => zone_count hx hb)).up (weight hx hb hc ha hB)
  next => exact Count.empty (by positivity)

theorem groups {δ : ℝ} (hr : 2 ≤ r) {j : ℕ} (hX : X = (2 : ℝ)^j) (hd : 4 ≤ X^d)
    (hl : ∀ z ∈ Z, ∃ b, Link z r d X b ∧ X^δ ≤ (b.den : ℝ)) :
    Band Z X ⊆ ⋃ i ∈ (↑(Finset.range j) : Set ℕ), Group Z r d δ X (2^i) := by
  rintro x ⟨z,hz,q,rfl,hq,hu,he⟩
  obtain ⟨b,hb,hd'⟩ := hl z hz
  obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near (den b) (by norm_num : (1:ℝ)<2)
  rw [pow_succ'] at h₂
  have hij : i < j := by
    by_contra! h
    have := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans h₁
    linarith [hb.1]
  refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hij,?_⟩
  rw [Group,ite_eq_left (hd'.trans h₂.le)]
  exact mem_iUnion₂.mpr ⟨(b : ℝ),⟨z,hz,b,rfl,h₁,h₂,close hd hr hb⟩,
    parent_zone (by positivity) hr hb h₁ hq hu he⟩

theorem absorbed {e α : ℝ} (K : ℝ) (he : e < α) :
    ∀ᶠ j : ℕ in atTop, j * K * ((2:ℝ)^j)^e ≤ ((2:ℝ)^j)^α := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (sub_pos.mpr he))
  have ht := h.mul_const K
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  change (j:ℝ)^1 / ((2:ℝ)^(α-e))^j * K < 1 at hj
  rw [pow_one, ← Real.rpow_mul_natCast (by norm_num),mul_comm (α-e),
    Real.rpow_natCast_mul (by norm_num),Real.rpow_sub (by positivity)] at hj
  field_simp at hj
  exact (mul_right_comm _ _ _).le.trans hj.le

theorem band_bound {α δ : ℝ} (hr : 2 ≤ r) (hd : 0 < d) (ha : α ≤ 2)
    (he : 2-d+δ*(α-r) < α) (hM : 1 ≤ M) (hZ : ∀ z ∈ Z, |z| ≤ M)
    (hl : ∀ X ≥ M, ∀ z ∈ Z, ∃ b, Link z r d X b ∧ X^δ ≤ (b.den : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Count (Band Z (2^j)) (C*((2:ℝ)^j)^α) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((absorbed (24*2^(r-α)) he).and ((ht.eventually (eventually_ge_atTop M)).and
      (((tendsto_rpow_atTop hd).comp ht).eventually (eventually_ge_atTop 4))))
  let C := (1+16*M)*((2:ℝ)^N)^(2-α)
  have hm : 0 < M := by linarith
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let X := (2:ℝ)^j
    have hx : 0 < X := by unfold X; positivity
    rcases lt_or_ge j N with hj|hj
    · apply (band_trivial (one_le_pow₀ (by norm_num)) hM hZ).up
      change (1+16*M)*X^(2:ℝ) ≤ _*X^α
      rw [show X^(2:ℝ) = X^(2-α)*X^α by rw [← Real.rpow_add hx, sub_add_cancel],← mul_assoc]
      unfold C X
      gcongr
      linarith
    obtain ⟨hs,hjM,hjd⟩ := hN j hj
    let G := fun i : ℕ => Group Z r d δ X (2^i)
    have nh : Count (↑(Finset.range j) : Set ℕ) j :=
      ⟨_,Subset.rfl,by simp⟩
    have hc' := nh.bundle (G := G)
      (by positivity : 0 ≤ C * (24*2^(r-α)) * X^(2-d+δ*(α-r)))
      (fun i hi => group_count hx (by positivity) hc.le (ha.trans hr)
        (ih i (Finset.mem_range.mp hi)))
    apply (hc'.restrict (groups hr rfl hjd (hl _ hjM))).up
    change _ ≤ C*X^α
    change (j:ℝ) * (24*2^(r-α)) * X^(2-d+δ*(α-r)) ≤ X^α at hs
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hc.le)
    exact le_of_eq (by ring)

end Sumsets.Back
