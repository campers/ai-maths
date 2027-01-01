module

public import Alternant

@[expose] public section

/-! The cube Vandermonde on three of the four positions vanishes in every prime
over the five reduced minors. -/

noncomputable section
namespace Froberg
open Matrix MvPolynomial
variable {R : Type} [CommRing R]

def tri (a b c : R) := (b-a)*(c-a)*(c-b)

def mark (x : Fin 4 → R) := tri (x 0^3) (x 1^3) (x 3^3)

def witness : S := W * mark X

lemma map_mark (φ : S →+* R) (x : Fin 4 → R) (h : ∀ i, φ (X i) = x i) :
    φ (mark X) = mark x := by
  simp only [mark, tri, map_pow, map_mul, map_sub, h]

private lemma pure (x : Fin 4 → R) :
    (powerMatrix x (exponents 1)).det = (vandermonde fun i => x i^3).det := by
  rw [← det_transpose (vandermonde _)]
  congr 1
  ext i j
  fin_cases i <;> simp [powerMatrix, exponents, vandermonde_apply, ← pow_mul]

private lemma mixed (x : Fin 4 → R) :
    (powerMatrix x (exponents 4)).det =
      -x 0 * tri (x 1^3) (x 2^3) (x 3^3) + x 1 * tri (x 0^3) (x 2^3) (x 3^3) -
       x 2 * tri (x 0^3) (x 1^3) (x 3^3) + x 3 * tri (x 0^3) (x 1^3) (x 2^3) := by
  let M := powerMatrix x (exponents 4)
  rw [det_succ_row M 1, Fin.sum_univ_four]
  have minor (j : Fin 4) :
      M.submatrix (1 : Fin 4).succAbove j.succAbove =
      (vandermonde (fun i => x (j.succAbove i)^3))ᵀ := by
    ext i l
    fin_cases i
    · change x _ ^ 0 = _ ^ 0
      simp
    · change x _ ^ 3 = _ ^ 1
      simp
    · change x _ ^ 6 = (x _ ^ 3) ^ 2
      rw [← pow_mul]
  have three (y : Fin 3 → R) :
      (vandermonde y).det = tri (y 0) (y 1) (y 2) := by
    rw [det_fin_three]
    simp [vandermonde_apply,tri]
    ring
  rw [minor,minor,minor,minor,det_transpose,det_transpose,det_transpose,det_transpose,
    three,three,three,three]
  change (-1 : R)^(1+0) * x 0^1 * tri (x 1^3) (x 2^3) (x 3^3) +
    (-1)^(1+1) * x 1^1 * tri (x 0^3) (x 2^3) (x 3^3) +
    (-1)^(1+2) * x 2^1 * tri (x 0^3) (x 1^3) (x 3^3) +
    (-1)^(1+3) * x 3^1 * tri (x 0^3) (x 1^3) (x 2^3) = _
  ring

private lemma vanish [IsDomain R] (x : Fin 4 → R)
    (h1 : (powerMatrix x (exponents 1)).det = 0)
    (h4 : (powerMatrix x (exponents 4)).det = 0) :
    (vandermonde x).det * mark x = 0 := by
  by_cases hx : (vandermonde x).det = 0
  · rw [hx,zero_mul]
  have hi := det_vandermonde_ne_zero_iff.mp hx
  rw [pure, det_vandermonde_eq_zero_iff] at h1
  rw [mixed] at h4
  obtain ⟨i,j,h,ne⟩ := h1
  have cases : ∀ a b : Fin 4, a < b → x a ^ 3 = x b ^ 3 → mark x = 0 := by
    intro a b hab he
    fin_cases a <;> fin_cases b <;> try (exact False.elim ((by decide : ¬ _) hab))
    all_goals norm_num at he
    · simp [mark,tri,he]
    · apply (mul_eq_zero.mp (show (x 0 - x 2) * mark x = 0 from ?_)).resolve_left
        (sub_ne_zero.mpr (hi.ne (by decide)))
      unfold mark tri
      unfold tri at h4
      rw [show x 2 ^ 3 = x 0 ^ 3 from he.symm] at h4
      linear_combination h4
    · simp [mark,tri,he]
    · apply (mul_eq_zero.mp (show (x 1 - x 2) * mark x = 0 from ?_)).resolve_left
        (sub_ne_zero.mpr (hi.ne (by decide)))
      unfold mark tri
      unfold tri at h4
      rw [show x 2 ^ 3 = x 1 ^ 3 from he.symm] at h4
      linear_combination h4
    · simp [mark,tri,he]
    · apply (mul_eq_zero.mp (show (x 3 - x 2) * mark x = 0 from ?_)).resolve_left
        (sub_ne_zero.mpr (hi.ne (by decide)))
      unfold mark tri
      unfold tri at h4
      rw [show x 2 ^ 3 = x 3 ^ 3 from he] at h4
      linear_combination h4
  rcases ne.lt_or_gt with hj | hj
  · rw [cases i j hj h,mul_zero]
  · rw [cases j i hj h.symm,mul_zero]

theorem radical {f : Fin 5 → S} (hf : ReducedAlternants f) : witness ∈ (BC f).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP,hpr⟩
  let φ := Ideal.Quotient.mk P
  let x : Fin 4 → (S ⧸ P) := fun i => φ (X i)
  have hg (j : Fin 5) : (powerMatrix x (exponents j)).det = 0 := by
    rw [← map_minor φ x (fun _ => rfl), ← hf, map_mul]
    have hz : φ (f j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hP (Ideal.subset_span (Set.mem_range_self j)))
    rw [hz,mul_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [witness, map_mul, map_W φ x (fun _ => rfl), map_mark φ x (fun _ => rfl)]
  exact vanish x (hg 1) (hg 4)

end Froberg
end
