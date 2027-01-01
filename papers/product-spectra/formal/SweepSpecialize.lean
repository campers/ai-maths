module

public import SweepCover
public import SpectrumDropTest
public import ExamplesTableQuestion

/-! Identification of the two integral polynomials with equation (25). -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Intervals Distribution Polynomial

noncomputable section

@[expose] def indexed (b : Bool) (n N : ℕ) : Prop :=
  if b then equationAt N n 1 8 (shift (36/((N:ℚ)-6)) n)
  else equationAt N n 587 1276 0

@[expose] def matchesForm (b : Bool) (n : ℕ) (l : List Triple) : Prop :=
  ∀ t : ℕ, C 8 * integral t l = pol b n (7 - 8*X : ℤ[X]) (C (t:ℤ))

variable {N n w L M R : ℕ} {l : List Triple}

theorem map_integral {b : Bool} (hm : matchesForm b n l) (t : ℕ) :
    C 8 * (integral t l).map (algebraMap ℤ ℚ) =
      (specialize (Distribution.family b n) (t:ℤ)).comp (C 7 - C 8*X) := by
  have h := congrArg (mapRingHom (algebraMap ℤ ℚ)) (hm t)
  rw [map_mul,map_pol] at h
  rw [spec]
  change _ = (compRingHom (C 7-C 8*X)) (pol b n X (C ((t:ℤ):ℚ)))
  rw [map_pol]
  change _ = pol b n (X.comp _) ((C ((t:ℤ):ℚ)).comp _)
  rw [X_comp,C_comp]
  have hm' : (mapRingHom (algebraMap ℤ ℚ)) (C (t:ℤ)) = C ((t:ℤ):ℚ) := by
    change (C (t:ℤ)).map _ = _
    rw [map_C]
    rfl
  rw [map_sub,map_mul,map_ofNat,map_ofNat,hm'] at h
  change C 8 * (mapRingHom (algebraMap ℤ ℚ)) (integral t l) = _
  simpa only [map_ofNat,show (mapRingHom (algebraMap ℤ ℚ)) X = X from map_X _] using h

theorem pull_back {b : Bool} (hm : matchesForm b n l) (t : ℕ)
    (hs : (integral t l).natDegree = 2*n →
      Irreducible ((integral t l).map (algebraMap ℤ ℚ))) :
    (specialize (Distribution.family b n) (t:ℤ)).natDegree = 2*n →
      Irreducible (specialize (Distribution.family b n) (t:ℤ)) := by
  intro he
  have h := map_integral hm t
  have hd : (C (7:ℚ)-C 8*X).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul (by norm_num),natDegree_X]
    rw [natDegree_C_mul (by norm_num),natDegree_C,natDegree_X]
    decide
  have hc := congrArg natDegree h
  rw [natDegree_comp,he,hd,mul_one,natDegree_C_mul (by norm_num),Pencil.degree_map] at hc
  have hu : IsUnit (C 8 : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have hi := (irreducible_mul_isUnit hu).mpr (hs hc)
  rw [mul_comm,h] at hi
  exact (Polynomial.irreducible_comp_iff.mp hi).1

theorem at_degree {b : Bool} (hm : matchesForm b n l) (hn : 1 ≤ n) (hN : 66822 ≤ N)
    (hi : indexed b n N)
    (hs : (integral (N-6) l).natDegree = 2*n →
      Irreducible ((integral (N-6) l).map (algebraMap ℤ ℚ))) : exponent N = 2*n := by
  let c : ℚ := 36/((N:ℚ)-6)
  have h₀ : 6 < (N:ℚ) := by exact_mod_cast (by omega : 6 < N)
  have ht : (((N-6:ℕ):ℤ):ℚ)*c = 36 := by
    rw [Int.cast_natCast,Nat.cast_sub (by omega),Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (sub_pos.mpr h₀).ne'
  have h₁ : (((N-6:ℕ):ℤ):ℚ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at ht
    norm_num at ht
  have hs := pull_back hm (N-6) hs
  suffices ∃ a b' r u : ℚ, branches a b' r c n ∧ u ≠ 0 ∧ equationAt N n a b' r ∧
      specialize (Distribution.family b n) ((N-6:ℕ):ℤ) = C u*equation a b' r c n by
    obtain ⟨a,b',r,u,hb,hu,he,heq⟩ := this
    rw [heq,natDegree_C_mul hu] at hs
    have hz := hs he.1
    rw [irreducible_mul_iff] at hz
    have hk : IsUnit (C u) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)
    exact degree_good hN hn hb rfl he.2.1 (hz.resolve_left (fun h => h.1.not_isUnit hk)).1
  cases b
  · exact ⟨587,1276,0,_,.inl ⟨rfl,rfl,rfl⟩,h₁,hi,full_spec n ht⟩
  exact ⟨1,8,shift c n,_,.inr ⟨rfl,rfl,rfl⟩,pow_ne_zero 2 (mul_ne_zero (by norm_num : (11:ℚ) ≠ 0) h₁),
    hi,side_spec n ht⟩

@[expose] def IntervalResult (b : Bool) (n L w : ℕ) : Prop :=
  ∀ N : ℕ, L ≤ N → N < L+w → indexed b n N → exponent N = 2*n

theorem interval {b : Bool} (hm : matchesForm b n l) (hn : 1 ≤ n) (hl : 66822 ≤ L)
    (hs : ∀ {i : ℕ}, i < w → sufficient l (2*n) (L-6) i) : IntervalResult b n L w := by
  intro N ha hb hi
  have h := hs (by omega : N-L < w)
  unfold sufficient at h
  rw [show L-6+(N-L)=N-6 by omega] at h
  exact at_degree hm hn (hl.trans ha) hi h

theorem pair (h : row n L M R) (hl : IntervalResult false n L (M-L))
    (hr : IntervalResult true n M (R+1-M)) (ha : L ≤ N) (hb : N ≤ R) :
    exponent N = 2*n := by
  rcases lt_or_ge N M with hm|hm
  · exact hl N ha (by omega) (h.1 N ha hm).2
  exact hr N hm (by omega) (h.2 N hm hb).2

end

end Sumsets.Spectra.IntegerFamily.Certificates
