module

public import CubicTriple
public import Radical
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

/-! A two-parameter quotient and a first-order deformation with all
coordinate and pairwise differences still units. -/

noncomputable section
namespace Froberg
open Matrix MvPolynomial

private abbrev T := MvPolynomial (Fin 2) ℂ

lemma plane {f : Fin 5 → S} (hf : ReducedAlternants f) :
    2 ≤ ringKrullDim (S ⧸ BC f) := by
  obtain ⟨z,hz⟩ := root
  let x : Fin 4 → T := triple (C z) (X 0) (X 1)
  let φ : S →+* T := (aeval x).toRingHom
  have hx (i : Fin 4) : φ (X i) = x i := aeval_X x i
  let ψ : T →+* ℂ := eval ![1,2]
  have hy (i : Fin 4) : (ψ.comp φ) (X i) = triple z 1 2 i := by
    rw [RingHom.comp_apply,hx]
    fin_cases i <;> simp [x,triple,ψ,T]
  have hw : φ W ≠ 0 := by
    intro he
    apply (det_vandermonde_ne_zero_iff.mpr (distinct z hz).1)
    rw [← map_W (ψ.comp φ) _ hy, RingHom.comp_apply,he,map_zero]
  have hq : ((C z : T)^2+C z+1)^2 = 0 := by
    have h : (C z : T)^2+C z+1 = 0 := by
      simpa only [map_add,map_pow,map_one,map_zero] using congrArg (C : ℂ →+* T) hz
    rw [h,zero_pow (by decide : 2 ≠ 0)]
  have hs : 2*(C z : T)+1 ≠ 0 := by
    intro he
    apply simple z hz
    simpa [ψ,T] using congrArg ψ he
  have hI : BC f ≤ RingHom.ker φ :=
    kill hf φ _ _ _ hx hq (mem_nonZeroDivisors_of_ne_zero hs)
      (mem_nonZeroDivisors_of_ne_zero hw)
  have sur : Function.Surjective φ := by
    let ι : Fin 2 → Fin 4 := ![0,3]
    have hi : (aeval x).comp (rename (R := ℂ) ι) = AlgHom.id ℂ T := by
      ext i : 1
      fin_cases i <;> simp [x,ι,triple,T]
    intro p
    exact ⟨rename ι p, DFunLike.congr_fun hi p⟩
  have hmap : ∀ a ∈ BC f, φ a = 0 := fun _ h => hI h
  apply le_trans _ (ringKrullDim_le_of_surjective (Ideal.Quotient.lift (BC f) φ hmap)
    (Ideal.Quotient.lift_surjective_of_surjective _ hmap sur))
  apply le_trans _ (ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := ℂ) (Fin 2))
  simpa [Nat.card_eq_fintype_card] using
    add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := ℂ)) 2

open TrivSqZeroExt DualNumber

private lemma infinitesimal (z : ℂ) (hz : z^2+z+1 = 0) :
    let r := (algebraMap ℂ (DualNumber ℂ)) z + ε
    (r^2+r+1)^2 = 0 ∧ r^3-1 ≠ 0 := by
  let w := (algebraMap ℂ (DualNumber ℂ)) z
  have hw : w^2+w+1 = 0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using
      congrArg (algebraMap ℂ (DualNumber ℂ)) hz
  have he : (ε : DualNumber ℂ)^2 = 0 := eps_pow_two
  change ((w+ε)^2+(w+ε)+1)^2 = 0 ∧ (w+ε)^3-1 ≠ 0
  constructor
  · rw [show (w+ε)^2+(w+ε)+1 = (2*w+1)*ε by linear_combination hw + he]
    rw [mul_pow,he,mul_zero]
  · intro h
    have hs := congrArg snd h
    have hn : z ≠ 0 := by intro h0; rw [h0] at hz; norm_num at hz
    have hc : (3:ℂ)*z^2 = 0 := by
      simp [pow_succ,w,TrivSqZeroExt.algebraMap_eq_inl] at hs
      linear_combination hs
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)) hc


/-- A tangent over the dual numbers kills the five generators but not
the witness. The boundary is invertible at the tangent. -/
theorem survives {f : Fin 5 → S} (hf : ReducedAlternants f) :
    ∀ m : ℕ, boundary ^ m * witness ∉ BC f := by
  obtain ⟨z,hz⟩ := root
  let r := (algebraMap ℂ (DualNumber ℂ)) z + ε
  let x := triple r 1 2
  let φ : S →+* DualNumber ℂ := (aeval x).toRingHom
  have hx (i : Fin 4) : φ (X i) = x i := aeval_X x i
  let π : DualNumber ℂ →+* ℂ := (fstHom ℂ ℂ ℂ).toRingHom
  have hr : π r = z := by
    change fst r = z
    simp [r,TrivSqZeroExt.algebraMap_eq_inl]
  have htwo : π 2 = 2 := map_ofNat _ 2
  have hy (i : Fin 4) : (π.comp φ) (X i) = triple z 1 2 i := by
    rw [RingHom.comp_apply,hx]
    fin_cases i <;> simp [x,triple,hr,htwo]
  have unit (c : DualNumber ℂ) (hc : π c ≠ 0) : IsUnit c :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hc)
  have wu : IsUnit (φ W) := by
    apply unit
    change (π.comp φ) W ≠ 0
    rw [map_W _ _ hy]
    exact det_vandermonde_ne_zero_iff.mpr (distinct z hz).1
  have hu (i : Fin 4) : IsUnit (φ (X i)) := by
    apply unit
    change (π.comp φ) (X i) ≠ 0
    rw [hy]
    exact (distinct z hz).2 i
  have hbu : IsUnit (φ boundary) := by
    rw [boundary,map_mul,map_prod,Fin.prod_univ_four]
    exact wu.mul ((((hu 0).mul (hu 1)).mul (hu 2)).mul (hu 3))
  have hn : IsUnit (2*r+1) := unit _ (by simpa [hr,htwo] using simple z hz)
  obtain ⟨hrr,h3⟩ := infinitesimal z hz
  have hI := kill hf φ r 1 2 hx hrr hn.mem_nonZeroDivisors wu.mem_nonZeroDivisors
  have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
  have hu3 : IsUnit ((2 : DualNumber ℂ)^3 - r^3) :=
    unit _ (by rw [map_sub,map_pow,map_pow,hr,hz3,htwo]; norm_num)
  have hu2 : IsUnit ((2 : DualNumber ℂ)^3 - 1) := unit _ (by rw [map_sub,map_pow,map_one,htwo]; norm_num)
  have hm : mark x ≠ 0 := by
    change ((r*1)^3-(1 : DualNumber ℂ)^3)*(2^3-1^3)*(2^3-(r*1)^3) ≠ 0
    rw [mul_one,one_pow,ne_eq,
      mul_right_mem_nonZeroDivisors_eq_zero_iff hu3.mem_nonZeroDivisors,
      mul_right_mem_nonZeroDivisors_eq_zero_iff hu2.mem_nonZeroDivisors]
    exact h3
  intro m h
  have hh : φ (boundary^m * witness) = 0 := hI h
  rw [map_mul,map_pow,mul_left_mem_nonZeroDivisors_eq_zero_iff
    (hbu.pow m).mem_nonZeroDivisors,witness,map_mul,
    mul_left_mem_nonZeroDivisors_eq_zero_iff wu.mem_nonZeroDivisors,map_mark φ x hx] at hh
  exact hm hh

theorem answer : Counterexample := by
  obtain ⟨f,hf⟩ := quotients
  refine ⟨valid,denominator,f,hf,fun _ hg => unique hg hf,plane hf,?_,witness,
    radical hf,survives hf⟩
  intro h
  apply survives hf 0
  have hw := radical hf
  rw [h.radical] at hw
  rw [pow_zero,one_mul]
  exact hw

end Froberg
end
