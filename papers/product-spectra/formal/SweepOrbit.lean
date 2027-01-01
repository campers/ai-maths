module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! A root in a binomial extension has a full orbit if its linear coefficient survives. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

variable {d p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

theorem root_count {P : K[X]} {u : ℕ → K} (hp : P ≠ 0)
    (h : ∀ i : ℕ, P.eval (u i) = 0)
    (hi : ∀ i j, i < d → j < d → u i = u j → i = j) :
    d ≤ P.natDegree := by
  classical
  have hsub : (Finset.range d).image u ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (h i))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (by
    intro i hl j hr hh
    exact hi i j (Finset.mem_range.mp hl) (Finset.mem_range.mp hr) hh),Finset.card_range] at hc
  exact hc.trans (P.roots.toFinset_card_le.trans (card_roots' P))

variable {y ζ : K} {P H : K[X]}

theorem all_rotations (hy : frobenius K p y = ζ*y)
    (hf : frobenius K p ζ = ζ) (hp : P.map (frobenius K p) = P)
    (he : P.eval y = 0) (i : ℕ) : P.eval (ζ^i*y) = 0 := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have h := congrArg (frobenius K p) ih
    rw [map_zero,← eval₂_at_apply,eval₂_eq_eval_map,hp,map_mul,map_pow,hf,hy,
      ← mul_assoc,← pow_succ] at h
    exact h

theorem large_at_base (hn : y ≠ 0) (hz : IsPrimitiveRoot ζ d)
    (hy : frobenius K p y = ζ*y) (hf : frobenius K p ζ = ζ)
    (hp : P.map (frobenius K p) = P) (he : P.eval y = 0)
    (hd : P.natDegree < d) : P = 0 := by
  by_contra h
  exact hd.not_ge (root_count (u:=fun i => ζ^i*y) h (all_rotations hy hf hp he)
    fun _ _ hi hj eq => hz.pow_inj hi hj (mul_right_cancel₀ hn eq))

theorem large_at_image (hn : y ≠ 0) (hz : IsPrimitiveRoot ζ d)
    (hy : frobenius K p y = ζ*y) (hf : frobenius K p ζ = ζ)
    (hh : H.map (frobenius K p) = H) (hl : H.coeff 1 ≠ 0) (hs : H.natDegree < d)
    (hp : P.map (frobenius K p) = P) (he : P.eval (H.eval y) = 0)
    (hnz : P ≠ 0) : d ≤ P.natDegree := by
  have ha : (P.comp H).map (frobenius K p) = P.comp H := by rw [map_comp,hp,hh]
  have hr := all_rotations hy hf ha (by rw [eval_comp,he])
  refine root_count (u:=fun i => H.eval (ζ^i*y)) hnz (fun i => ?_) ?_
  · rw [← eval_comp]
    exact hr i
  intro i j hi hj h
  let R (k : ℕ) := H.comp (C (ζ^k)*X)
  have b (k : ℕ) : (R k).natDegree < d := by
    have hX := natDegree_C_mul_le (ζ^k) (X : K[X])
    rw [natDegree_X] at hX
    exact (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hX)).trans_lt (by simpa using hs)
  have hs' : R i - R j = 0 := by
    apply large_at_base hn hz hy hf
    · simp only [R,Polynomial.map_sub,map_comp,hh,Polynomial.map_mul,map_C,map_X,Polynomial.map_pow,map_pow,hf]
    · simpa only [R,eval_sub,eval_comp,eval_mul,eval_C,eval_X,sub_eq_zero] using h
    · exact (natDegree_sub_le _ _).trans_lt (max_lt (b i) (b j))
  have hc := congrArg (fun Q : K[X] => Q.coeff 1) (sub_eq_zero.mp hs')
  simp only [R,comp_C_mul_X_coeff,pow_one] at hc
  exact hz.pow_inj hi hj (mul_left_cancel₀ hl hc)

end Sumsets.Spectra.IntegerFamily.Certificates
