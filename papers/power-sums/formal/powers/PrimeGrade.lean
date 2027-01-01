module

public import PrimeQuadric
public import FourPowers
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace PowerSum
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "R" => MvPolynomial (Fin 4) ℂ
local notation "𝒢" => homogeneousSubmodule (Fin 4) ℂ

lemma ps_hom (n : ℕ) : (ps n : R).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i n

lemma psIdeal_hom (n : ℕ) :
    (Ideal.span {ps 2,ps n} : Ideal R).IsHomogeneous 𝒢 := by
  apply Ideal.homogeneous_span
  rintro x (rfl | hx)
  · exact ⟨2, ps_hom 2⟩
  rw [Set.mem_singleton_iff] at hx
  rw [hx]
  exact ⟨n, ps_hom n⟩

private lemma part_product (x : R) {f : R} {n : ℕ} (hf : f.IsHomogeneous n) (j : ℕ) :
    homogeneousComponent j (x * f) =
      (∑ i ∈ Finset.range (x.totalDegree + 1),
        if j = i + n then homogeneousComponent i x * f else 0) := by
  conv_lhs => rw [← sum_homogeneousComponent x]
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i x).mul hf)

private lemma part_mul (x : R) {f : R} {n : ℕ} (hf : f.IsHomogeneous n) (i : ℕ) :
    homogeneousComponent (i+n) (x * f) = homogeneousComponent i x * f := by
  rw [part_product x hf]
  simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · next h => rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

lemma col_one_hom {I : Ideal R} (hI : I.IsHomogeneous 𝒢) {x : R}
    (hx : SetLike.IsHomogeneousElem 𝒢 x) :
    (I.colon {x}).IsHomogeneous 𝒢 := by
  obtain ⟨d, hd⟩ := hx
  intro i z hz
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]
  rw [Submodule.mem_colon_singleton] at hz ⊢
  change z * x ∈ I at hz
  change homogeneousComponent i z * x ∈ I
  rw [← part_mul _ ((mem_homogeneousSubmodule d x).mp hd)]
  exact homogeneousComponent_mem_of_mem hI hz _

lemma col_hom {I J : Ideal R} (hI : I.IsHomogeneous 𝒢) (hJ : J.IsHomogeneous 𝒢) :
    (I.colon (J : Set R)).IsHomogeneous 𝒢 := by
  intro i z hz
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]
  rw [Submodule.mem_colon] at hz ⊢
  intro q hq
  change homogeneousComponent i z * q ∈ I
  rw [← sum_homogeneousComponent q, Finset.mul_sum]
  refine I.sum_mem (fun j _ => ?_)
  rw [← part_mul _ (homogeneousComponent_isHomogeneous j q)]
  exact homogeneousComponent_mem_of_mem hI (hz _ (homogeneousComponent_mem_of_mem hJ hq j)) _

/-- A homogeneous element in the ideal below the second degree
is already a multiple of the quadric. -/
lemma quadric_low {n e : ℕ} (he : e < n) {A : R} (hA : A.IsHomogeneous e)
    (ha : A ∈ Ideal.span {ps 2,ps n}) : ps 2 ∣ A := by
  obtain ⟨p,q,h⟩ := Ideal.mem_span_pair.mp ha
  have eq := congrArg (homogeneousComponent e) h
  have hz : homogeneousComponent e (q * ps n) = 0 := by
    rw [part_product q (ps_hom n)]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  rw [map_add, hz, add_zero, homogeneousComponent_eq_self hA] at eq
  rw [← eq, part_product p (ps_hom 2)]
  apply Finset.dvd_sum
  intro i _
  split
  · exact dvd_mul_left _ _
  · exact dvd_zero _

lemma split_low {n d : ℕ} (hn : 2*d<n) (J K : Ideal R) (hJ : J.IsHomogeneous 𝒢)
    (hK : K.IsHomogeneous 𝒢)
    (hJK : ∀ p, p ∈ J ↔ ∀ q ∈ K, p*q ∈ Ideal.span {ps 2,ps n})
    (hKJ : ∀ p, p ∈ K ↔ ∀ q ∈ J, p*q ∈ Ideal.span {ps 2,ps n})
    (h : ps d ∈ J ⊔ K) : ps d ∈ J ∨ ps d ∈ K := by
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
  let A := homogeneousComponent d x
  let B := homogeneousComponent d y
  have ha : A ∈ J := homogeneousComponent_mem_of_mem hJ hx d
  have hb : B ∈ K := homogeneousComponent_mem_of_mem hK hy d
  have hs : A+B = ps d := by
    unfold A B
    rw [← map_add, he, homogeneousComponent_eq_self (ps_hom d)]
  have hdiv : ps 2 ∣ A * B := quadric_low (show d+d<n by omega)
    ((homogeneousComponent_isHomogeneous d x).mul (homogeneousComponent_isHomogeneous d y))
    ((hJK A).mp ha B hb)
  rw [← hs]
  rcases quadric_prime.dvd_or_dvd hdiv with h|h
  · apply Or.inr
    apply K.add_mem _ hb
    rw [hKJ]
    intro q _
    exact Ideal.mem_of_dvd _ (dvd_mul_of_dvd_left h q) (Ideal.subset_span (by simp))
  · apply Or.inl
    apply J.add_mem ha
    rw [hJK]
    intro q _
    exact Ideal.mem_of_dvd _ (dvd_mul_of_dvd_left h q) (Ideal.subset_span (by simp))

/-- Switch the first element of a regular triple to the end. -/
private lemma rotate_mem {S : Type*} [CommRing S] [IsDomain S] {H P Q t : S}
    (hr : Three H P Q) (h : H*t ∈ Ideal.span {P,Q}) : t ∈ Ideal.span {P,Q} := by
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp h
  have hb : Q*b ∈ Ideal.span {H,P} :=
    Ideal.mem_span_pair.mpr ⟨t,-a, by linear_combination -he⟩
  obtain ⟨c,d,hb'⟩ := Ideal.mem_span_pair.mp (hr.2 b hb)
  rw [← hb'] at he
  obtain ⟨e,he'⟩ := hr.1.2 (a+d*Q) ⟨t-c*Q, by linear_combination he⟩
  refine Ideal.mem_span_pair.mpr ⟨e,c,mul_left_cancel₀ hr.1.1 ?_⟩
  linear_combination he - P*he'

lemma sum_cancel {n : ℕ} (hn : 2 < n) (h5 : n ≠ 5) {t : R}
    (h : ps 1*t ∈ Ideal.span {ps 2,ps n}) : t ∈ Ideal.span {ps 2,ps n} := by
  have hr := (regular_three ℂ 1 2 n (by decide) (by decide) hn).mpr (by
    simp only [Nat.gcd_one_left, Nat.div_one]
    constructor
    · rintro ⟨_,⟨u,hu⟩,_⟩
      omega
    · rintro ⟨d, _, hd, _, hd'⟩
      omega)
  exact rotate_mem ((three_iff_regular _ _ _).mpr hr).1 h

/-- Use regularity of the triple in increasing order and interchange
the last two elements. -/
lemma fourth_cancel {n : ℕ} (hn : 8 < n) (h4 : 4 ∣ n) {t : R}
    (h : ps 4*t ∈ Ideal.span {ps 2,ps n}) : t ∈ Ideal.span {ps 2,ps n} := by
  have hr := (regular_three ℂ 2 4 n (by decide) (by decide) (by omega)).mpr (by
    rw [Nat.gcd_eq_left h4]
    norm_num
    omega)
  obtain ⟨hp,hq⟩ := ((three_iff_regular _ _ _).mpr hr).1
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp h
  have hb : ps n*b ∈ Ideal.span {ps 2,ps 4} :=
    Ideal.mem_span_pair.mpr ⟨-a,t,by linear_combination -he⟩
  obtain ⟨c,d,hb'⟩ := Ideal.mem_span_pair.mp (hq b hb)
  rw [← hb'] at he
  obtain ⟨e,he'⟩ := hp.2 (t-d*ps n) ⟨a+c*ps n, by linear_combination -he⟩
  exact Ideal.mem_span_pair.mpr ⟨e,d,by linear_combination -he'⟩

end PowerSum
