module

public import FourPowers

@[expose] public section

namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ
local notation:max "I" n:max => (Ideal.span {ps 2, ps n} : Ideal R)

private theorem hom_ps (n : ℕ) : (ps n : R).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa only [one_mul] using (isHomogeneous_X ℂ i).pow n

/-- Restrict to the line through an isotropic point. The power of the
line parameter in a nonzero homogeneous restriction must be at least n. -/
private theorem outside {n d : ℕ} {f : R} (hd : d < n) (hf : f.IsHomogeneous d)
    (x : Fin 4 → ℂ) (hx : eval x (ps 2) = 0) (hne : eval x f ≠ 0) : f ∉ I n := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
  let φ := eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)
  have hline (t : ℂ) (g : R) : (φ g).eval t = eval (t • x) g := by
    have he : (Polynomial.evalRingHom t).comp φ = eval (t • x) := by
      apply ringHom_ext
      · intro c
        simp [φ]
      · intro i
        simp [φ]
        exact mul_comm _ _
    exact DFunLike.congr_fun he g
  have eq : Polynomial.C (eval x f) * Polynomial.X ^ d =
      (φ b * Polynomial.C (eval x (ps n))) * Polynomial.X ^ n := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, hline]
    have ht := congrArg (eval (t • x)) hab
    rw [map_add, map_mul, map_mul, (hom_ps 2).eval_smul, (hom_ps n).eval_smul,
      hf.eval_smul, hx, mul_zero, mul_zero, zero_add] at ht
    simp only [Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination -ht
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) eq
  simp [Polynomial.coeff_mul_X_pow', hd.not_ge, hne] at hc

private theorem bad_product {n d e : ℕ} {f g : R} (hd : d < n) (he : e < n)
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e)
    (x y : Fin 4 → ℂ) (hx : eval x (ps 2) = 0) (hy : eval y (ps 2) = 0)
    (hx' : eval x f ≠ 0) (hy' : eval y g ≠ 0)
    (h : f * g ∈ I n) : ¬(I n).IsPrime := by
  intro hp
  exact (hp.mem_or_mem h).elim (outside hd hf x hx hx') (outside he hg y hy hy')

private theorem bad_five : ¬(I 5).IsPrime := by
  let e3 : R := X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 2 * X 3 + X 1 * X 2 * X 3
  let e4 : R := X 0 * X 1 * X 2 * X 3
  let f : R := C 2 * ps 4 - ps 1 * ps 3 - C 2 * e4
  let x : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
  have hx : eval x (ps 2) = 0 := by simp [x, ps, Fin.sum_univ_four, Complex.I_sq]
  have h4 : e4.IsHomogeneous 4 :=
    (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul
      (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3)
  have hf : f.IsHomogeneous 4 :=
    (((hom_ps 4).C_mul 2).sub ((hom_ps 1).mul (hom_ps 3))).sub (h4.C_mul 2)
  refine bad_product (by decide) (by decide) (hom_ps 1) hf x x hx hx ?_ ?_ ?_
  · simp [ps, x, Fin.sum_univ_four]
    intro h
    have hi := congrArg Complex.re h
    norm_num at hi
  · simp [f, e4, ps, x, Fin.sum_univ_four, show Complex.I ^ 4 = 1 by
      rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul]]
    rw [show (1 + Complex.I) * (1 + -Complex.I) = 2 by linear_combination -Complex.I_sq]
    norm_num
  · refine Ideal.mem_span_pair.mpr ⟨-(ps 3 + 2 * e3), 2, ?_⟩
    simp only [f, e3, e4, ps, Fin.sum_univ_four, map_ofNat]
    ring

private theorem bad_eight : ¬(I 8).IsPrime := by
  let y : Fin 4 → R := fun i => X i ^ 2
  let s := y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3
  let t : R := X 0 * X 1 * X 2 * X 3
  let u := y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by decide : 0 < 2)
  have hf (i : Fin 4) : (y i).IsHomogeneous 2 := (isHomogeneous_X ℂ i).pow 2
  have hs : s.IsHomogeneous 4 :=
    ((((((hf 0).mul (hf 1)).add ((hf 0).mul (hf 2))).add ((hf 0).mul (hf 3))).add
      ((hf 1).mul (hf 2))).add ((hf 1).mul (hf 3))).add ((hf 2).mul (hf 3))
  have ht : t.IsHomogeneous 4 :=
    (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul
      (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3)
  let x : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
  have hx : eval x (ps 2) = 0 := by simp [x, ps, Fin.sum_univ_four, Complex.I_sq]
  refine bad_product (by decide) (by decide) (hs.sub (ht.C_mul r)) (hs.add (ht.C_mul r))
    x x hx hx ?_ ?_ ?_
  · simp [s, y, t, x, Complex.I_sq]
  · simp [s, y, t, x, Complex.I_sq]
  have hu : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℂ))).map
      (C : ℂ →+* R)
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  refine Ideal.mem_span_pair.mpr ⟨-(ps 2 ^ 3 - 4 * ps 2 * s + 4 * u), 1, ?_⟩
  rw [show (s - C r * t) * (s + C r * t) = s ^ 2 - 2 * t ^ 2 by
    have h : (C r : R) ^ 2 = 2 := by rw [← map_pow, hr, map_ofNat]
    linear_combination -t ^ 2 * h]
  simp only [ps, Fin.sum_univ_four, s, t, u, y]
  ring

/-- The divided odd power sum of two squares. -/
private noncomputable def divSum (i j : Fin 4) (m : ℕ) : R :=
  ∑ k ∈ Finset.range m, (X i ^ 2) ^ k * (-(X j ^ 2)) ^ (m - 1 - k)

private theorem divSum_mul (i j : Fin 4) (m : ℕ) (ho : Odd m) :
    divSum i j m * (X i ^ 2 + X j ^ 2) = X i ^ (2 * m) + X j ^ (2 * m) := by
  rw [pow_mul, pow_mul]
  simpa only [divSum, sub_neg_eq_add, ho.neg_pow] using
    geom_sum₂_mul (X i ^ 2 : R) (-(X j ^ 2)) m

private theorem divSum_hom (i j : Fin 4) (m : ℕ) : (divSum i j m).IsHomogeneous (2 * (m - 1)) := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have h := (((isHomogeneous_X ℂ i).pow 2).pow k).mul
    ((((isHomogeneous_X ℂ j).pow 2).neg).pow (m - 1 - k))
  have hk' := Finset.mem_range.mp hk
  convert h using 1
  omega

private theorem bad_twice_odd (m : ℕ) (hm : 1 < m) (ho : Odd m) : ¬(I (2 * m)).IsPrime := by
  let f : R := X 0 ^ 2 + X 1 ^ 2
  let g := divSum 0 1 m - divSum 2 3 m
  let x : Fin 4 → ℂ := ![1, 0, Complex.I, 0]
  let y : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
  have hx : eval x (ps 2) = 0 := by simp [x, ps, Fin.sum_univ_four, Complex.I_sq]
  have hy : eval y (ps 2) = 0 := by simp [y, ps, Fin.sum_univ_four, Complex.I_sq]
  have hf : f.IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ 0).pow 2).add ((isHomogeneous_X ℂ 1).pow 2)
  have hg : g.IsHomogeneous (2 * (m - 1)) := (divSum_hom 0 1 m).sub (divSum_hom 2 3 m)
  refine bad_product (by omega) (by omega) hf hg x y hx hy ?_ ?_ ?_
  · simp [f, x]
  · have hz (k : ℕ) : (0 : ℂ) ^ k * 0 ^ (m - 1 - k) = 0 := by
      by_cases hk : k = 0
      · simp [hk, zero_pow (by omega : m - 1 ≠ 0)]
      · simp [zero_pow hk]
    simp [g, divSum, y, Complex.I_sq, hz, Nat.ne_of_gt (show 0 < m by omega)]
  · refine Ideal.mem_span_pair.mpr ⟨-divSum 2 3 m, 1, ?_⟩
    simp only [ps, Fin.sum_univ_four, f, g]
    linear_combination -divSum_mul 0 1 m ho - divSum_mul 2 3 m ho

/-- The exceptional quadric pairs have explicit zero divisors in the quotient. -/
theorem quadric_bad (n : ℕ) (hn : 2 < n) (he : n = 5 ∨ n = 8 ∨ n % 4 = 2) :
    ¬(Ideal.span {ps 2, ps n} : Ideal R).IsPrime := by
  rcases he with rfl | rfl | h
  · exact bad_five
  · exact bad_eight
  · rw [show n = 2 * (n / 2) by omega]
    exact bad_twice_odd _ (by omega) ⟨n / 4, by omega⟩

end PowerSum
