module

public import PrimePhase
public import PrimeGrade
public import PrimePatch
public import PrimeDepth

@[expose] public section

/-!
# Recovering primeness from a low-degree separator

The two ideals are mutual annihilators modulo the defining equations.
The chart calculation first puts a low-degree power sum into their sum after
clearing powers of the two chart coordinates. Two depth arguments
remove these powers. Primeness of the quadric then prevents a nontrivial splitting.
-/

namespace PowerSum
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "R" => MvPolynomial (Fin 4) ℂ
local notation "𝒢" => homogeneousSubmodule (Fin 4) ℂ
local notation:max "I" n:max => (Ideal.span {ps 2, ps n} : Ideal R)

section

variable {S : Type*} [CommRing S]

private def cleared (L : Ideal S) (u : S) : Ideal S where
  carrier := {t | ∃ m : ℕ, u^m*t ∈ L}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n, ?_⟩
    rw [mul_add,pow_add, mul_assoc, mul_left_comm (u^m) (u^n),mul_assoc]
    exact L.add_mem (L.mul_mem_left _ hm) (L.mul_mem_left _ hn)
  smul_mem' := by
    rintro x y ⟨m,hm⟩
    refine ⟨m, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact L.mul_mem_left _ hm

private lemma escape_iff (L : Ideal S) (t u : S) :
    u ∈ (L.colon {t}).radical ↔ ∃ m : ℕ, u^m*t ∈ L := by
  simp only [Ideal.mem_radical_iff, Submodule.mem_colon_singleton, smul_eq_mul]

lemma clear_two (L : Ideal S) (u v : S)
    (h : ∀ t, u*t ∈ L → v*t ∈ L → t ∈ L)
    (t : S) (h1 : ∃ m : ℕ, u^m*t ∈ L) (h2 : ∃ n : ℕ, v^n*t ∈ L) : t ∈ L := by
  obtain ⟨m,hm⟩ := h1
  obtain ⟨n,hn⟩ := h2
  induction m generalizing t with
  | zero => simpa using hm
  | succ m ihm =>
    induction n generalizing t with
    | zero => simpa using hn
    | succ n ihn =>
      apply h
      · exact ihm (u*t) (by rwa [← mul_assoc, ← pow_succ]) (by
          rw [mul_left_comm]
          exact L.mul_mem_left _ hn)
      · exact ihn (fun x hx hy => ihm x hx (by
          rw [pow_succ', mul_assoc]
          exact L.mul_mem_left _ hy)) (v*t) (by
            rw [mul_left_comm]
            exact L.mul_mem_left _ hm) (by rwa [← mul_assoc, ← pow_succ])

end

private lemma both_axes (L : Ideal R) (h : ∀ z : ℂ, z^2 = -1 →
    X 0 + C z * X 1 ∈ L) : X 0 ∈ L ∧ X 1 ∈ L := by
  have a := h Complex.I Complex.I_sq
  have b := h (-Complex.I) (by rw [neg_sq, Complex.I_sq])
  rw [map_neg,neg_mul] at b
  have hu : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℂ))).map
      (C : ℂ →+* R)
  constructor
  · apply (L.unit_mul_mem_iff_mem hu).mp
    convert L.add_mem a b using 1
    ring
  · have hi : IsUnit (C Complex.I : R) :=
      (isUnit_iff_ne_zero.mpr Complex.I_ne_zero).map (C : ℂ →+* R)
    apply (L.unit_mul_mem_iff_mem (hu.mul hi)).mp
    convert L.sub_mem a b using 1
    ring

private lemma fill_pair (n d : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    (hreg : ∀ {t : R}, ps d * t ∈ I n → t ∈ I n)
    (J K : Ideal R)
    (hJK : ∀ p, p ∈ J ↔ ∀ q ∈ K, p*q ∈ I n)
    (hKJ : ∀ p, p ∈ K ↔ ∀ q ∈ J, p*q ∈ I n)
    (hx : ∃ m : ℕ, (X 0)^m*ps d ∈ J ⊔ K)
    (hy : ∃ m : ℕ, (X 1)^m*ps d ∈ J ⊔ K) : ps d ∈ J ⊔ K := by
  have hint : J ⊓ K ≤ I n := by
    intro t ht
    have cancel (u : R) (hu : ∃ m : ℕ, u^m*ps d ∈ J ⊔ K) :
        ∃ m : ℕ, u^m*t ∈ I n := by
      obtain ⟨m, h⟩ := hu
      obtain ⟨x,hx',y,hy',he⟩ := Submodule.mem_sup.mp h
      refine ⟨m, hreg ?_⟩
      rw [mul_left_comm, ← mul_assoc, ← he, add_mul]
      exact (I n).add_mem ((hJK _).mp hx' t ht.2) ((hKJ _).mp hy' t ht.1)
    exact clear_two _ _ _ (depth_cancel n hn ho) t (cancel _ hx) (cancel _ hy)
  exact clear_two _ _ _ (depth_fill n hn ho J K hJK hKJ hint) _ hx hy

private lemma local_fill (n d : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    (hreg : ∀ {t : R}, ps d * t ∈ I n → t ∈ I n)
    (hsum : ∀ L : Ideal R, ps 2 ∈ L →
      (∀ i j : Fin 4, X i * X j * (X j ^ (n-2) - X i ^ (n-2)) ∈ L) →
      ∀ k : Fin 4, ∃ m : ℕ, X k ^ m * ps d ∈ L)
    (J K : Ideal R) (hJ : J.IsHomogeneous 𝒢) (hK : K.IsHomogeneous 𝒢)
    (hJK : ∀ p, p ∈ J ↔ ∀ q ∈ K, p*q ∈ I n)
    (hKJ : ∀ p, p ∈ K ↔ ∀ q ∈ J, p*q ∈ I n) : ps d ∈ J ⊔ K := by
  let L : Ideal R := J ⊔ K
  have h2 : ps 2 ∈ L :=
    Ideal.mem_sup_left ((hJK _).mpr fun q _ => (I n).mul_mem_right q
      (Ideal.subset_span (by simp)))
  have hp (z : ℂ) (hz : z^2 = -1) :
      X 0 + C z * X 1 ∈ (L.colon {ps d}).radical := by
    let u : R := X 0 + C z * X 1
    let M := cleared L u
    have hm : ps 2 ∈ M := ⟨0, by simpa using h2⟩
    have haxis (i : Fin 4) : X i ∈ (M.colon {ps d}).radical :=
      (escape_iff M _ _).mpr (hsum M hm (patch_minors n hn z hz J K hJ hK hJK hKJ) i)
    have hu : u ∈ (M.colon {ps d}).radical :=
      Ideal.add_mem _ (haxis 0) (Ideal.mul_mem_left _ _ (haxis 1))
    obtain ⟨k, ⟨l,h⟩⟩ := (escape_iff M _ _).mp hu
    apply (escape_iff L _ _).mpr
    refine ⟨l+k, ?_⟩
    rw [pow_add, mul_assoc]
    exact h
  obtain ⟨hx,hy⟩ := both_axes _ hp
  exact fill_pair n d hn ho hreg J K hJK hKJ
    ((escape_iff L _ _).mp hx) ((escape_iff L _ _).mp hy)

private theorem quadric_criterion (n d : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    (hreg : ∀ {t : R}, ps d * t ∈ I n → t ∈ I n)
    (hsum : ∀ L : Ideal R, ps 2 ∈ L →
      (∀ i j : Fin 4, X i * X j * (X j ^ (n-2) - X i ^ (n-2)) ∈ L) →
      ∀ k : Fin 4, ∃ m : ℕ, X k ^ m * ps d ∈ L) (hdeg : 2*d < n) :
    (Ideal.span {ps 2,ps n} : Ideal R).IsPrime := by
  rw [(psIdeal_hom n).isPrime_iff]
  constructor
  · intro ht
    have hI : (1 : R) ∈ I n := by rw [ht]; trivial
    obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hI
    have := congrArg (eval (fun _ => (0 : ℂ))) he
    simp [ps,zero_pow (show n ≠ 0 by omega)] at this
  intro f g hf _ hfg
  let J := (I n).colon {f}
  let K := (I n).colon (J : Set R)
  have hg : g ∈ J :=
    Submodule.mem_colon_singleton.mpr (show g*f ∈ I n from mul_comm f g ▸ hfg)
  have hKJ (p : R) : p ∈ K ↔ ∀ q ∈ J, p*q ∈ I n := Submodule.mem_colon
  have hfk : f ∈ K := by
    rw [hKJ]
    intro q hq
    rw [mul_comm]
    exact Submodule.mem_colon_singleton.mp hq
  have hJK (p : R) : p ∈ J ↔ ∀ q ∈ K, p*q ∈ I n := by
    constructor
    · intro hp q hq
      rw [mul_comm]
      exact (hKJ q).mp hq p hp
    · intro h
      exact Submodule.mem_colon_singleton.mpr (h f hfk)
  have hJ : J.IsHomogeneous 𝒢 := col_one_hom (psIdeal_hom n) hf
  have hK : K.IsHomogeneous 𝒢 := col_hom (psIdeal_hom n) hJ
  have h := local_fill n d hn ho hreg hsum J K hJ hK hJK hKJ
  rcases split_low hdeg J K hJ hK hJK hKJ h with h|h
  · exact .inl (hreg ((hJK _).mp h f hfk))
  · exact .inr (hreg ((hKJ _).mp h g hg))

/-- Every odd degree above two except five gives a prime ideal with the
quadric. In particular this covers the odd family in Kumar, Remark 4.10. -/
theorem quadric_odd (n : ℕ) (hn : 2 < n) (ho : Odd n) (h5 : n ≠ 5) :
    (Ideal.span {ps 2,ps n} : Ideal R).IsPrime := by
  have hodd : Odd (n-2) := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨k-1, by omega⟩
  exact quadric_criterion n 1 hn (.inl ho) (sum_cancel hn h5) (phase_sum _ hodd) hn

/-- The quartic relation separates complementary components when
four divides the higher degree and that degree exceeds eight. -/
theorem quadric_four (n : ℕ) (hn : 2 < n) (h4 : 4 ∣ n) (h8 : n ≠ 8) :
    (Ideal.span {ps 2,ps n} : Ideal R).IsPrime := by
  by_cases hh : n = 4
  · subst n
    exact quadric_criterion 4 1 hn (.inr h4) (sum_cancel hn (by decide)) phase_unit hn
  have ht : 8 < n := by omega
  exact quadric_criterion n 4 hn (.inr h4) (fourth_cancel ht h4)
    (phase_four _ (by omega)) ht

end PowerSum
