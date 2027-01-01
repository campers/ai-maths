module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Cancellation and containment for regular pairs and triples. -/

namespace PowerSum

variable {R : Type*} [CommRing R]

/-- The first two regularity conditions on the ring itself. -/
def Two (p q : R) : Prop := p ≠ 0 ∧ ∀ z : R, p ∣ q * z → p ∣ z

/-- The regularity conditions for a triple, before requiring a proper ideal. -/
def Three (p q r : R) : Prop :=
  Two p q ∧ ∀ z : R, r * z ∈ Ideal.span {p, q} → z ∈ Ideal.span {p, q}

private theorem regular_mod (I : Ideal R) (x : R) :
    IsSMulRegular (R ⧸ (I • (⊤ : Submodule R R))) x ↔
      ∀ z : R, x * z ∈ I → z ∈ I := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_on_quot_iff_lsmul_comap_eq]
  constructor
  · intro h z hz
    rw [← h]
    exact hz
  · intro h
    exact le_antisymm (fun z hz => h z hz) (fun _ hz => I.mul_mem_left x hz)

variable [IsDomain R]

/-- The proper-ideal condition upgrades weak regularity to regularity. -/
theorem three_iff_regular (p q r : R) :
    Three p q r ∧ (1 : R) ∉ Ideal.span {p, q, r} ↔ RingTheory.Sequence.IsRegular R [p, q, r] := by
  simp only [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_iff_fin,
    List.length_cons, List.length_nil, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rw [regular_mod, regular_mod, regular_mod, Ideal.smul_eq_mul, Ideal.mul_top, ne_comm,
    Ideal.ne_top_iff_one]
  have h₂ : Ideal.ofList [p, q] = Ideal.span {p, q} :=
    congrArg Ideal.span (Set.ext fun x => by simp)
  have h₃ : Ideal.ofList [p, q, r] = Ideal.span {p, q, r} :=
    congrArg Ideal.span (Set.ext fun x => by simp)
  simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.take_zero, List.take_succ_cons,
    List.getElem_cons_zero, List.getElem_cons_succ, Ideal.ofList_nil, Ideal.ofList_singleton, h₂, h₃,
    Ideal.mem_bot, Ideal.mem_span_singleton, Three, Two, and_assoc]
  refine and_congr_left' ⟨fun hp z hz => (mul_eq_zero.mp hz).resolve_left hp, ?_⟩
  exact fun h hp => one_ne_zero (h 1 (by rw [hp, zero_mul]))

/-- Every relation on a regular pair is a multiple of its basic relation. -/
private theorem pair_syzygy {p q A B : R} (hp : Two p q) (h : A * p + B * q = 0) :
    ∃ c : R, B = c * p ∧ A = -c * q := by
  have hd : p ∣ q * B := ⟨-A, by linear_combination h⟩
  obtain ⟨c, hc⟩ := hp.2 _ hd
  refine ⟨c, by rw [hc, mul_comm], mul_right_cancel₀ hp.1 ?_⟩
  linear_combination h - q * hc

private theorem cross_relation {p q u v z A B C D : R} (hp : Two p q)
    (ha : A * p + B * q = u * z) (hb : C * p + D * q = v * z) :
    ∃ c : R, u * D - v * B = c * p ∧ u * C - v * A = -c * q :=
  pair_syzygy hp (by linear_combination u * hb - v * ha)

/-- If a regular triple annihilates a class modulo a regular pair, the class is zero. -/
theorem three_cancel (p q u v w z : R) (hp : Two p q) (hu : Three u v w)
    (ha : u * z ∈ Ideal.span {p, q}) (hb : v * z ∈ Ideal.span {p, q})
    (hc : w * z ∈ Ideal.span {p, q}) : z ∈ Ideal.span {p, q} := by
  obtain ⟨A₁, B₁, h₁⟩ := Ideal.mem_span_pair.mp ha
  obtain ⟨A₂, B₂, h₂⟩ := Ideal.mem_span_pair.mp hb
  obtain ⟨A₃, B₃, h₃⟩ := Ideal.mem_span_pair.mp hc
  obtain ⟨c₁₂, h₁₂, h₁₂'⟩ := cross_relation hp h₁ h₂
  obtain ⟨c₁₃, h₁₃, _⟩ := cross_relation hp h₁ h₃
  obtain ⟨c₂₃, h₂₃, _⟩ := cross_relation hp h₂ h₃
  have h : u * c₂₃ - v * c₁₃ + w * c₁₂ = 0 := by
    apply mul_right_cancel₀ hp.1
    linear_combination -u * h₂₃ + v * h₁₃ - w * h₁₂
  have hw : w * c₁₂ ∈ Ideal.span {u, v} :=
    Ideal.mem_span_pair.mpr ⟨-c₂₃, c₁₃, by linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (hu.2 _ hw)
  rw [← hab] at h₁₂ h₁₂'
  -- Adjust the two representations by multiples of the relation (-q,p).
  obtain ⟨s, hs⟩ := hu.1.2 (A₁ - b * q) ⟨A₂ + a * q, by linear_combination -h₁₂'⟩
  obtain ⟨t, ht⟩ := hu.1.2 (B₁ + b * p) ⟨B₂ - a * p, by linear_combination -h₁₂⟩
  refine Ideal.mem_span_pair.mpr ⟨s, t, mul_left_cancel₀ hu.1.1 ?_⟩
  linear_combination h₁ - p * hs - q * ht

/-- Any two-generated ideal containing a regular triple is the unit ideal. -/
theorem three_in_span_pair (p q r u v : R) (h : Three p q r)
    (hp : p ∈ Ideal.span {u, v}) (hq : q ∈ Ideal.span {u, v})
    (hr : r ∈ Ideal.span {u, v}) : (1 : R) ∈ Ideal.span {u, v} := by
  obtain ⟨A, B, h₁⟩ := Ideal.mem_span_pair.mp hp
  obtain ⟨C, D, h₂⟩ := Ideal.mem_span_pair.mp hq
  have hu : u * (A * D - B * C) ∈ Ideal.span {p, q} :=
    Ideal.mem_span_pair.mpr ⟨D, -B, by linear_combination -D * h₁ + B * h₂⟩
  have hv : v * (A * D - B * C) ∈ Ideal.span {p, q} :=
    Ideal.mem_span_pair.mpr ⟨-C, A, by linear_combination C * h₁ - A * h₂⟩
  have hd : r * (A * D - B * C) ∈ Ideal.span {p, q} := by
    obtain ⟨E, F, h₃⟩ := Ideal.mem_span_pair.mp hr
    rw [← h₃, add_mul, mul_assoc, mul_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ E hu) (Ideal.mul_mem_left _ F hv)
  obtain ⟨a, b, hΔ⟩ := Ideal.mem_span_pair.mp (h.2 _ hd)
  obtain ⟨l, hl, _⟩ := pair_syzygy h.1 (A := D - a * u) (B := -B - b * u)
    (by linear_combination -D * h₁ + B * h₂ - u * hΔ)
  obtain ⟨m, hm, _⟩ := pair_syzygy h.1 (A := -C - a * v) (B := A - b * v)
    (by linear_combination C * h₁ - A * h₂ - v * hΔ)
  refine Ideal.mem_span_pair.mpr ⟨m, -l, mul_right_cancel₀ h.1.1 ?_⟩
  linear_combination h₁ - u * hm + v * hl

end PowerSum
