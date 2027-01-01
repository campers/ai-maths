module

public import Spacing
public import ScaleMatching

/-! Nested compact bands and uniform subdivision of the unit interval. -/

public section
noncomputable section
open Set
namespace Sumsets.Window
open Node

variable (t : Window) (c : Node)

/-- Finite unions of closed intervals at depth n below c. -/
@[expose] def stage : ℕ → Node → Set ℝ
  | 0, d => d.band t.w
  | n+1, d => ⋃ i : Fin (t.N d), stage n (t.child d i)

theorem compact_stage (n : ℕ) : IsCompact (t.stage n c) := by
  induction n generalizing c with
  | zero => exact isCompact_closedBall _ _
  | succ n ih =>
    rw [stage]
    exact isCompact_iUnion fun i => ih (t.child c i)

theorem thinner (n : ℕ) : t.stage (n+1) c ⊆ t.stage n c := by
  induction n generalizing c with
  | zero =>
    rw [stage]
    exact iUnion_subset (fun i => t.subband c i)
  | succ n ih =>
    conv_lhs => rw [stage]
    conv_rhs => rw [stage]
    exact iUnion_mono fun i => ih (t.child c i)

theorem inside (n : ℕ) : t.stage n c ⊆ c.band t.w :=
  antitone_nat_of_succ_le (f := fun j => t.stage j c) (t.thinner c) (Nat.zero_le n)

@[expose] def body : Set ℝ := ⋂ n : ℕ, t.stage n c

theorem compact_body : IsCompact (t.body c) := by
  exact (t.compact_stage c 0).of_isClosed_subset
    (isClosed_iInter fun n => (t.compact_stage c n).isClosed) (iInter_subset _ 0)

private theorem cross {T z : ℝ} (hl : c.Q ≤ T) (n : ℕ)
    (hn : T < c.Q + n) (hz : z ∈ t.stage n c) :
    ∃ d : Node, T < d.Q ∧ d.Q ≤ 4096*t.A * T ^ t.θ ∧ z ∈ d.band t.w := by
  induction n generalizing c with
  | zero => simp [hl.not_gt] at hn
  | succ n ih =>
    rw [stage] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases h : (t.child c i).Q ≤ T
    · have g : c.Q + 1 ≤ (t.child c i).Q := by exact_mod_cast t.increases c i
      apply ih (t.child c i) h _ hi
      push_cast at hn
      linarith
    refine ⟨t.child c i, lt_of_not_ge h, (t.upper c i).trans ?_, t.inside (t.child c i) n hi⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow c.positive.le hl (by linarith [t.large])) (by have := t.base; positivity)

/-- This property of the root set is all that the matching argument needs. -/
theorem at_scale {z : ℝ} (hz : z ∈ t.body root) {T : ℝ} (ht : 1 ≤ T) :
    ∃ d : Node, T < d.Q ∧ d.Q ≤ 4096*t.A * T ^ t.θ ∧
      |z - d.x| ≤ 1 / (64 * d.Q ^ t.w) := by
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hr : root.Q = 1 := by simp [Q, root]
  obtain ⟨d,hd,hu,ha⟩ := t.cross root (hr.trans_le ht) n (by linarith) (mem_iInter.mp hz n)
  exact ⟨d,hd,hu,d.band_iff.mp ha⟩



theorem scales {z : ℝ} (hz : z ∈ t.body root) : Scales z t.w t.θ (4096*t.A) := by
  intro T ht
  obtain ⟨d,hd,hu,ha⟩ := t.at_scale hz ht
  refine ⟨d.q,hd,hu,d.p,ha.trans ?_⟩
  have := d.positive
  exact one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (by norm_num))

variable (u v : Param)

private theorem nonneg : 0 ≤ t.N c * u.val := mul_nonneg (by positivity) u.prop.1

def digit : Fin (t.N c) := ⟨⌊t.N c * u.val⌋₊, by
  rw [Nat.floor_lt (t.nonneg c u)]
  have hp : (0 : ℝ) < t.N c := Nat.cast_pos.mpr (t.Npos c)
  exact mul_lt_of_lt_one_right hp u.prop.2⟩

def residual : Param :=
  ⟨t.N c * u.val - (t.digit c u).val, sub_nonneg.mpr (Nat.floor_le (t.nonneg c u)), by
    change t.N c * u.val - (⌊t.N c * u.val⌋₊ : ℝ) < 1
    linarith only [Nat.lt_floor_add_one (t.N c * u.val)]⟩

theorem code_eq : (t.digit c u).val + (t.residual c u).val = t.N c * u.val := by
  simp [residual]

theorem split (h : t.digit c u ≠ t.digit c v) :
    t.N c * |u.val - v.val| ≤ 2 * |((t.digit c v).val : ℝ) - (t.digit c u).val| := by
  have hb := unit_bound (t.residual c u) (t.residual c v)
  have hf := t.far c h
  rw [abs_sub_comm u.val, ← Nat.abs_cast (R := ℝ) (t.N c), ← abs_mul, mul_sub,
    ← code_eq, ← code_eq, add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith only [hb,hf,unit_bound (t.residual c v) (t.residual c u)])

theorem persists (h : t.digit c u = t.digit c v) :
    |u.val - v.val| / c.Q^t.b ≤
      |(t.residual c u).val - (t.residual c v).val| / (t.child c (t.digit c u)).Q^t.b := by
  have hp := c.positive
  have hi := (t.child c (t.digit c u)).positive
  have he : (t.residual c u).val - (t.residual c v).val = t.N c * (u.val - v.val) := by
    rw [mul_sub, ← code_eq, ← code_eq, h]
    ring
  have hg : (t.child c (t.digit c u)).Q^t.b ≤ (t.N c : ℝ) * c.Q^t.b := by
    refine (Real.rpow_le_rpow hi.le (t.upper c _) t.bpos.le).trans ?_
    exact le_trans (le_mul_of_one_le_left (by have := t.Rpos c; positivity) (by norm_num))
      (t.allowance c)
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t.N c)),
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm (t.N c : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)

theorem loss_ge_one : 1 ≤ t.w/t.b := (le_div_iff₀ t.bpos).mpr (by linarith [t.order,t.high])

theorem loss_pos : 0 < t.w/t.b := zero_lt_one.trans_le t.loss_ge_one

theorem split_bound {x y : ℝ} (h : t.digit c u ≠ t.digit c v)
    (hx : x ∈ (t.child c (t.digit c u)).band t.w)
    (hy : y ∈ (t.child c (t.digit c v)).band t.w) :
    (|u.val - v.val| / c.Q^t.b) ^ (t.w/t.b) ≤ 67108864 * |x-y| := by
  have hp := c.positive
  have ha := t.base
  have hn : (0 : ℝ) < t.N c := Nat.cast_pos.mpr (t.Npos c)
  have hd : |u.val - v.val|^(t.w/t.b) ≤ |u.val-v.val| :=
    Real.rpow_le_self_of_le_one (abs_nonneg _) (unit_bound u v) t.loss_ge_one
  have hh := t.split c u v h
  have hg := t.separate c h hx hy
  have h₁ : (t.N c : ℝ) * |u.val-v.val| ≤ 4 * (t.R c)^2 * |x-y| := by
    linarith only [hh,hg]
  have h₂ : 4 * (t.R c)^2 ≤ 67108864 * (t.N c : ℝ) * c.Q^t.w := by
    have hc := mul_le_mul_of_nonneg_right (t.count c) (by positivity : 0 ≤ c.Q^t.w)
    rw [mul_assoc, ← Real.rpow_add hp, sub_add_cancel, two_mul, Real.rpow_add hp] at hc
    unfold R
    nlinarith only [hc,sq_nonneg (t.A*c.Q^t.θ)]
  rw [Real.div_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul hp.le,
    mul_div_cancel₀ _ t.bpos.ne']
  apply (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ c.Q^t.w)).trans
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  apply h₁.trans
  exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans_eq (by ring)

/-- The interval picked after n steps by the code u. -/
def trail : ℕ → Node → Param → Set ℝ
  | 0, d, _ => d.band t.w
  | n+1, d, u => trail n (t.child d (t.digit d u)) (t.residual d u)

theorem trail_in (n : ℕ) (u : Param) : t.trail n c u ⊆ t.stage n c := by
  induction n generalizing c u with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [stage, trail]
    exact (ih _ _).trans (subset_iUnion (fun i : Fin (t.N c) => t.stage n (t.child c i)) (t.digit c u))

private theorem trail_mono (u : Param) (n : ℕ) :
    t.trail (n+1) c u ⊆ t.trail n c u := by
  induction n generalizing c u with
  | zero => exact t.subband c (t.digit c u)
  | succ n ih => exact ih _ _

private theorem trail_exists (u : Param) (n : ℕ) :
    (t.trail n c u).Nonempty ∧ IsCompact (t.trail n c u) := by
  induction n generalizing c u with
  | zero =>
    have := c.positive
    exact ⟨⟨c.x, c.band_iff.mpr (by rw [sub_self, abs_zero]; positivity)⟩, isCompact_closedBall _ _⟩
  | succ n ih => exact ih _ _

def follows (u : Param) (x : ℝ) := ∀ n, x ∈ t.trail n c u

theorem follows_in {u : Param} {x : ℝ} (h : t.follows c u x) : x ∈ t.body c :=
  mem_iInter.mpr fun n => t.trail_in c n u (h n)

theorem coded (u : Param) : ∃ x : ℝ, t.follows c u x := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => t.trail n c u) (t.trail_mono c u) (fun n => (t.trail_exists c u n).1)
    (t.trail_exists c u 0).2 (fun n => (t.trail_exists c u n).2.isClosed)
  exact ⟨x, mem_iInter.mp hx⟩

private theorem depth_bound (n : ℕ) (u v : Param) {x y : ℝ}
    (hx : t.follows c u x) (hy : t.follows c v y)
    (h : 1 / (c.Q + n) < |u.val - v.val| / c.Q^t.b) :
    (|u.val - v.val| / c.Q^t.b) ^ (t.w/t.b) ≤ 67108864 * |x-y| := by
  induction n generalizing c u v with
  | zero =>
    rw [Nat.cast_zero, add_zero] at h
    exact (h.not_ge (div_le_div₀ (by norm_num) (unit_bound u v) c.positive
      (Real.self_le_rpow_of_one_le c.one t.low))).elim
  | succ n ih =>
    by_cases he : t.digit c u = t.digit c v
    · let d := t.child c (t.digit c u)
      have hp : c.Q + (n+1 : ℕ) ≤ d.Q + n := by
        have h₁ : c.Q + 1 ≤ d.Q := by
          unfold d
          exact_mod_cast t.increases c (t.digit c u)
        push_cast
        linarith
      have hv : t.follows d (t.residual c v) y := by
        intro j
        unfold d
        rw [he]
        exact hy (j+1)
      have := c.positive
      have hm := t.persists c u v he
      have hg := (one_div_le_one_div_of_le (by positivity) hp).trans_lt (h.trans_le hm)
      exact (Real.rpow_le_rpow (by positivity) hm t.loss_pos.le).trans
        (ih d _ _ (fun j => hx (j+1)) hv hg)
    · exact t.split_bound c u v he (hx 1) (hy 1)

theorem decode_bound (u v : Param) {x y : ℝ}
    (hx : t.follows c u x) (hy : t.follows c v y) :
    (|u.val - v.val| / c.Q^t.b) ^ (t.w/t.b) ≤ 67108864 * |x-y| := by
  by_cases h : u.val = v.val
  · rw [h, sub_self, abs_zero, zero_div, Real.zero_rpow (t.loss_pos.ne')]
    positivity
  have hp := c.positive
  have ha := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_gt (c.Q^t.b / |u.val - v.val|)
  apply t.depth_bound c n u v hx hy
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact (div_lt_iff₀ ha).mp (by linarith only [hn,hp])

end Sumsets.Window
