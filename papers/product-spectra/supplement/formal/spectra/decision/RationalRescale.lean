module

public import RationalRoute

/-! Equivalence with the two chains at their original scale. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Many

namespace Stage

/-- The witness in Proposition 5, with the two lengths kept visible. -/
def witness (D : Data) (d j : ℝ) (m n : ℕ) : Prop :=
  ∃ (r p : ℝ) (P Q : Entry),
    0 < r ∧ r ≤ p ∧ r ≤ cut D j ∧
    Chain D d (cut D j) m (beginAt D r p) P ∧
    P.p = 1 ∧ P.floors D ∧ P.V j = D.a j ∧
    Chain D d (cut D j) n P Q ∧ Q.floors D ∧
    (∃ i ∈ D.I, 0 < D.a i ∧ D.a i * Q.p ≤ D.M i) ∧
    ∃ t, Permit D d t ∧ Q.J ≤ (2-d*(1+t))*Q.p

variable {D : Data} {d j t u c : ℝ} {m n : ℕ} {P Q : Entry}

theorem firstJump (h : Chain D d c m P Q) (hm : 0 < m) :
    c ≤ D.W * P.p ∧ P.floors D := by
  induction h with
  | nil => omega
  | @snoc k A R T f s ih =>
    by_cases hk : k = 0
    · subst k
      cases f
      obtain ⟨_,_,hc,_,hw,_,hf,_⟩ := s
      exact ⟨hc.trans hw,hf⟩
    exact ih (Nat.pos_of_ne_zero hk)

theorem compatible {r p : ℝ} (hj : j ∈ D.I) (hp : r ≤ p) (hc : r ≤ cut D j)
    (h : Chain D d (cut D j) m (beginAt D r p) P) (ht : P.p = 1) (hf : P.floors D) :
    initial D j r p := by
  refine ⟨hp,hc,?_⟩
  by_cases hm : m = 0
  · subst m
    cases h
    refine ⟨?_,hf D.x D.mem⟩
    change p = 1 at ht
    rw [ht,mul_one]
    exact (cut_le hj).trans D.wide.le
  obtain ⟨hw,hf'⟩ := firstJump h (Nat.pos_of_ne_zero hm)
  exact ⟨hw,hf' D.x D.mem⟩

theorem safe_iff (hu : 0 < u) (hq : u*Q.p = 1) :
    safe D u ↔ ∃ i ∈ D.I, 0 < D.a i ∧ D.a i*Q.p ≤ D.M i := by
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
  conv_rhs => rw [← mul_le_mul_iff_right₀ hu,mul_left_comm u,hq,mul_one,mul_comm u]

theorem cost_iff (hu : 0 < u) (hq : u*Q.p = 1) :
    u*Q.J ≤ 2-d*(1+t) ↔ Q.J ≤ (2-d*(1+t))*Q.p := by
  conv_rhs => rw [← mul_le_mul_iff_right₀ hu,mul_left_comm u _ Q.p,hq,mul_one]

theorem normalized_iff (hj : j ∈ D.I) (ha : 0 < D.a j) :
    (∃ t, Permit D d t ∧ normalized D d j t m n) ↔ witness D d j m n := by
  constructor
  · rintro ⟨t,ht,u,hs,r,p,hi,hw⟩
    obtain ⟨P,hm,hp,hf,hv,hw'⟩ :=
      (Finite.walk_iff m (visit_respects d u t j hj n)).mp hw
    obtain ⟨Q,hn,hq,he,hb⟩ := (Finite.walk_iff n (stop_respects D d u t)).mp hw'
    exact ⟨r,p,P,Q,hi.positive (cut_pos hj ha),hi.1,hi.2.1,hm,hp,hf,hv,hn,hq,
      (safe_iff hs.positive he).mp hs,t,ht,(cost_iff hs.positive he).mp hb⟩
  rintro ⟨r,p,P,Q,_,hr,hc,hm,hp,hf,hv,hn,hq,hi,t,ht,hb⟩
  have hpos : 0 < Q.p := by
    have h := hn.bound
    rw [hp,mul_one] at h
    exact (pow_pos (zero_lt_one.trans D.gt) n).trans_le h
  let u := Q.p⁻¹
  have hu : 0 < u := inv_pos.mpr hpos
  have he : u*Q.p = 1 := inv_mul_cancel₀ hpos.ne'
  exact ⟨t,ht,u,(safe_iff hu he).mpr hi,r,p,compatible hj hr hc hm hp hf,
    (Finite.walk_iff m (visit_respects d u t j hj n)).mpr ⟨P,hm,hp,hf,hv,
      (Finite.walk_iff n (stop_respects D d u t)).mpr ⟨Q,hn,hq,he,(cost_iff hu he).mpr hb⟩⟩⟩

end Stage

end Sumsets.Spectra.Decide
