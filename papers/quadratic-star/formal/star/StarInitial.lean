module

public import StarBase
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The nine quadratic relations form a Gröbner basis

Use the lexicographic order with e first. The normal monomials are
separated by four polynomial parametrizations. On the first one,
the rule e ↦ t E, z ↦ a E identifies the two terms of ae − tz.
On monomials avoiding ae the exponent data are still recoverable.
The second parametrization is symmetric and the remaining two are
coordinate projections.
-/

@[expose] public section
namespace StarExample.Initial

open MvPolynomial
open scoped MonomialOrder

def index : Coord → Fin 8
  | .e => 0
  | .a => 1
  | .b => 2
  | .c => 3
  | .d => 4
  | .z => 5
  | .w => 6
  | .t => 7

theorem index_injective : Function.Injective index := by
  intro i j h
  cases i <;> cases j <;> first | rfl | contradiction

noncomputable local instance : Fintype Coord := Fintype.ofInjective index index_injective
local instance : LinearOrder Coord := LinearOrder.lift' index index_injective

noncomputable def lex : MonomialOrder Coord := MonomialOrder.lex

abbrev Exps := Coord →₀ ℕ
abbrev Poly (k : Type*) [CommRing k] := MvPolynomial Coord k

def left : Rel → Coord
  | .ab | .aw | .ae => .a
  | .cd | .cz => .c
  | .bz | .be => .b
  | .dw => .d
  | .zw => .z

def right : Rel → Coord
  | .ab => .b
  | .cd => .d
  | .bz | .cz => .z
  | .aw | .dw | .zw => .w
  | .ae | .be => .e

noncomputable def exponent (r : Rel) : Exps := Finsupp.single (left r) 1 + Finsupp.single (right r) 1

def Normal (d : Exps) : Prop := ∀ r, ¬ exponent r ≤ d

theorem squarefree (r : Rel) (i : Coord) : exponent r i ≤ 1 := by
  cases r <;> cases i <;> simp [exponent, left, right]

private theorem Normal.pair {d : Exps} (h : Normal d) (r : Rel) :
    d (left r) = 0 ∨ d (right r) = 0 := by
  by_contra hn
  apply h r
  intro i
  have hne : left r ≠ right r := by cases r <;> decide
  simp only [exponent, add_apply, Finsupp.single_apply]
  by_cases he : i = left r
  · subst i
    simp [hne]
    omega
  by_cases he' : i = right r
  · subst i
    simp [he]
    omega
  simp [he, he']

variable {k : Type*} [CommRing k]

noncomputable def quadric (r : Rel) : Poly k := eqs X r

noncomputable def quadrics (k : Type*) [CommRing k] : Ideal (Poly k) :=
  Ideal.span (Set.range quadric)

noncomputable def leadingMonomial (r : Rel) : Poly k := monomial (exponent r) 1

theorem leading_product (r : Rel) :
    (leadingMonomial r : Poly k) = X (left r) * X (right r) := by
  simp [leadingMonomial, exponent, X, monomial_mul_monomial]

private theorem lower (i j : Coord) (hi : i ≠ .e) (hj : j ≠ .e) (l : Coord) :
    Finsupp.single i 1 + Finsupp.single j 1 ≺[lex] Finsupp.single l 1 + Finsupp.single .e 1 := by
  refine ⟨.e, ?_, ?_⟩
  · intro v hv
    have h : ¬v < Coord.e := by cases v <;> decide
    exact (h hv).elim
  · change (Finsupp.single i 1 + Finsupp.single j 1 : Exps) Coord.e <
      (Finsupp.single l 1 + Finsupp.single Coord.e 1 : Exps) Coord.e
    simp [Finsupp.single_apply, Ne.symm hi, Ne.symm hj]

theorem leading_term [IsDomain k] (r : Rel) :
    lex.leadingTerm (quadric r : Poly k) = leadingMonomial r := by
  have hprod (i j : Coord) :
      lex.leadingTerm (X i * X j : Poly k) = monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : k) := by
    rw [MonomialOrder.leadingTerm_mul, MonomialOrder.leadingTerm_X, MonomialOrder.leadingTerm_X]
    simp [X, monomial_mul_monomial]
  cases r <;> simp only [quadric, eqs, leadingMonomial, exponent, left, right]
  · exact hprod _ _
  · exact hprod _ _
  · exact hprod _ _
  · exact hprod _ _
  · exact hprod _ _
  · exact hprod _ _
  · exact hprod _ _
  · rw [MonomialOrder.leadingTerm_sub_of_lt, hprod]
    simp only [MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _), MonomialOrder.degree_X]
    exact lower .t .z (by decide) (by decide) .a
  · rw [MonomialOrder.leadingTerm_sub_of_lt, hprod]
    simp only [MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _), MonomialOrder.degree_X]
    exact lower .t .w (by decide) (by decide) .b

theorem leading_degree [IsDomain k] (r : Rel) :
    lex.degree (quadric r : Poly k) = exponent r := by
  have h := leading_term (k := k) r
  replace h := congrArg lex.degree h
  classical
  simpa [leadingMonomial, MonomialOrder.degree_leadingTerm, MonomialOrder.degree_monomial] using h

theorem monic [IsDomain k] (r : Rel) : lex.Monic (quadric r : Poly k) := by
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, leading_degree]
  have h := leading_term (k := k) r
  replace h := congrArg (fun p : Poly k => p.coeff (exponent r)) h
  simpa [leadingMonomial, MonomialOrder.leadingTerm, leading_degree, coeff_monomial,
    MonomialOrder.leadingCoeff] using h

/-- Two nonlinear components and two coordinate spaces. -/
inductive Chart where
  | u | v | f | h
  deriving DecidableEq

noncomputable def parameters : Chart → Coord → Poly k
  | .u, .b | .u, .c | .u, .w => 0
  | .u, .e => X .t * X .e
  | .u, .z => X .a * X .e
  | .v, .a | .v, .d | .v, .z => 0
  | .v, .e => X .t * X .e
  | .v, .w => X .b * X .e
  | .f, .b | .f, .d | .f, .e | .f, .z | .f, .w => 0
  | .h, .a | .h, .c | .h, .e | .h, .z | .h, .w => 0
  | _, i => X i

noncomputable def chart (c : Chart) : Poly k →+* Poly k :=
  eval₂Hom C (parameters c)

theorem chart_quadric (c : Chart) (r : Rel) : chart c (quadric r : Poly k) = 0 := by
  cases c <;> cases r <;>
    simp [chart, quadric, eqs, parameters, mul_assoc, mul_comm]

def Visible : Chart → Exps → Prop
  | .u, d => d .b = 0 ∧ d .c = 0 ∧ d .w = 0
  | .v, d => d .a = 0 ∧ d .d = 0 ∧ d .z = 0
  | .f, d => d .b = 0 ∧ d .d = 0 ∧ d .e = 0 ∧ d .z = 0 ∧ d .w = 0
  | .h, d => d .a = 0 ∧ d .c = 0 ∧ d .e = 0 ∧ d .z = 0 ∧ d .w = 0

private theorem Normal.visible {d : Exps} (h : Normal d) : ∃ c, Visible c d := by
  have ab : d .a = 0 ∨ d .b = 0 := h.pair .ab
  have cd : d .c = 0 ∨ d .d = 0 := h.pair .cd
  have bz : d .b = 0 ∨ d .z = 0 := h.pair .bz
  have cz : d .c = 0 ∨ d .z = 0 := h.pair .cz
  have aw : d .a = 0 ∨ d .w = 0 := h.pair .aw
  have dw : d .d = 0 ∨ d .w = 0 := h.pair .dw
  have zw : d .z = 0 ∨ d .w = 0 := h.pair .zw
  have ae : d .a = 0 ∨ d .e = 0 := h.pair .ae
  have be : d .b = 0 ∨ d .e = 0 := h.pair .be
  by_cases hz : d .z = 0
  · by_cases hw : d .w = 0
    · by_cases ha : d .a = 0
      · by_cases hd : d .d = 0
        · exact ⟨.v, ha, hd, hz⟩
        · by_cases hb : d .b = 0
          · exact ⟨.u, hb, cd.resolve_right hd, hw⟩
          · exact ⟨.h, ha, cd.resolve_right hd, be.resolve_left hb, hz, hw⟩
      · by_cases hc : d .c = 0
        · exact ⟨.u, ab.resolve_left ha, hc, hw⟩
        · exact ⟨.f, ab.resolve_left ha, cd.resolve_left hc, ae.resolve_left ha, hz, hw⟩
    · exact ⟨.v, aw.resolve_right hw, dw.resolve_right hw, hz⟩
  · exact ⟨.u, bz.resolve_right hz, cz.resolve_right hz, zw.resolve_left hz⟩

private theorem product {M : Type*} [CommMonoid M] (p : Coord → M) :
    ∏ i, p i = p .e * p .a * p .b * p .c * p .d * p .z * p .w * p .t := by
  have h : (Finset.univ : Finset Coord) =
      {.e, .a, .b, .c, .d, .z, .w, .t} := by
    ext i
    cases i <;> simp
  rw [h]
  simp [mul_assoc]

noncomputable def image : Chart → Exps → Exps
  | .u, d => Finsupp.single .t (d .e) + Finsupp.single .e (d .e) +
      Finsupp.single .a (d .a) + Finsupp.single .d (d .d) + Finsupp.single .a (d .z) +
      Finsupp.single .e (d .z) + Finsupp.single .t (d .t)
  | .v, d => Finsupp.single .t (d .e) + Finsupp.single .e (d .e) +
      Finsupp.single .b (d .b) + Finsupp.single .c (d .c) + Finsupp.single .b (d .w) +
      Finsupp.single .e (d .w) + Finsupp.single .t (d .t)
  | _, d => d

private theorem chart_monomial {c : Chart} {d : Exps} (hd : Visible c d) (a : k) :
    chart c (monomial d a) = monomial (image c d) a := by
  rw [chart, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), product]
  cases c
  · obtain ⟨hb, hc, hw⟩ := hd
    simp [parameters, hb, hc, hw, mul_pow, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, add_assoc, image]
  · obtain ⟨ha, hd', hz⟩ := hd
    simp [parameters, ha, hd', hz, mul_pow, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, add_assoc, image]
  · obtain ⟨hb, hd', he, hz, hw⟩ := hd
    have h : d.prod (fun i n => (X i : Poly k) ^ n) = monomial d 1 := prod_X_pow_eq_monomial
    rw [Finsupp.prod_fintype] at h
    · rw [product] at h
      simp [parameters, hb, hd', he, hz, hw, image] at h ⊢
      rw [h, C_mul_monomial, mul_one]
    · intro i
      exact pow_zero _
  · obtain ⟨ha, hc, he, hz, hw⟩ := hd
    have h : d.prod (fun i n => (X i : Poly k) ^ n) = monomial d 1 := prod_X_pow_eq_monomial
    rw [Finsupp.prod_fintype] at h
    · rw [product] at h
      simp [parameters, ha, hc, he, hz, hw, image] at h ⊢
      rw [h, C_mul_monomial, mul_one]
    · intro i
      exact pow_zero _

private theorem chart_zero {c : Chart} {d : Exps} (hd : ¬Visible c d) (a : k) :
    chart c (monomial d a) = 0 := by
  have hz : ∃ i, (parameters c i : Poly k) = 0 ∧ d i ≠ 0 := by
    by_contra h
    have zero (i : Coord) (hi : (parameters c i : Poly k) = 0) : d i = 0 := by
      by_contra hne
      exact h ⟨i, hi, hne⟩
    apply hd
    cases c
    · exact ⟨zero .b rfl, zero .c rfl, zero .w rfl⟩
    · exact ⟨zero .a rfl, zero .d rfl, zero .z rfl⟩
    · exact ⟨zero .b rfl, zero .d rfl, zero .e rfl, zero .z rfl, zero .w rfl⟩
    · exact ⟨zero .a rfl, zero .c rfl, zero .e rfl, zero .z rfl, zero .w rfl⟩
  obtain ⟨i, hi, hne⟩ := hz
  rw [chart, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ i), mul_zero]
  rw [hi, zero_pow hne]

private theorem image_injective {c : Chart} {d d' : Exps}
    (h : Normal d) (h' : Normal d') (v : Visible c d) (v' : Visible c d')
    (heq : image c d = image c d') : d = d' := by
  cases c
  · have h₁ : d .a = 0 ∨ d .e = 0 := h.pair .ae
    have h₂ : d' .a = 0 ∨ d' .e = 0 := h'.pair .ae
    obtain ⟨hb, hc, hw⟩ := v
    obtain ⟨hb', hc', hw'⟩ := v'
    have ha := congrArg (fun x : Exps => x .a) heq
    have hd := congrArg (fun x : Exps => x .d) heq
    have he := congrArg (fun x : Exps => x .e) heq
    have ht := congrArg (fun x : Exps => x .t) heq
    simp [image] at ha hd he ht
    apply Finsupp.ext
    intro i
    cases i <;> omega
  · have h₁ : d .b = 0 ∨ d .e = 0 := h.pair .be
    have h₂ : d' .b = 0 ∨ d' .e = 0 := h'.pair .be
    obtain ⟨ha, hd, hz⟩ := v
    obtain ⟨ha', hd', hz'⟩ := v'
    have hb := congrArg (fun x : Exps => x .b) heq
    have hc := congrArg (fun x : Exps => x .c) heq
    have he := congrArg (fun x : Exps => x .e) heq
    have ht := congrArg (fun x : Exps => x .t) heq
    simp [image] at hb hc he ht
    apply Finsupp.ext
    intro i
    cases i <;> omega
  · exact heq
  · exact heq

/-- The four evaluations jointly separate the normal monomials. -/
theorem normal_zero {p : Poly k} (hn : ∀ d ∈ p.support, Normal d)
    (hc : ∀ c, chart c p = 0) : p = 0 := by
  by_contra hp
  obtain ⟨d, hd⟩ := (support_nonempty.mpr hp)
  obtain ⟨c, v⟩ := (hn d hd).visible
  have h := congrArg (fun f : Poly k => f.coeff (image c d)) (hc c)
  rw [p.as_sum, map_sum, coeff_sum] at h
  change _ = 0 at h
  rw [Finset.sum_eq_single_of_mem d hd] at h
  · rw [chart_monomial v, coeff_monomial, ite_eq_left rfl] at h
    exact (mem_support_iff.mp hd) h
  · intro e he hne
    by_cases ve : Visible c e
    · have hi : image c e ≠ image c d :=
        fun hi => hne (image_injective (hn e he) (hn d hd) ve v hi)
      rw [chart_monomial ve, coeff_monomial, ite_eq_right (Ne.symm hi)]
    · rw [chart_zero ve]
      rfl

theorem chart_mem {p : Poly k} (h : p ∈ quadrics k) (c : Chart) : chart c p = 0 := by
  have hle : quadrics k ≤ RingHom.ker (chart c) := by
    rw [quadrics, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    exact RingHom.mem_ker.mpr (chart_quadric c r)
  exact RingHom.mem_ker.mp (hle h)

private theorem combination_mem (f : Rel → Poly k) (g : Rel →₀ Poly k) :
    Finsupp.linearCombination (Poly k) f g ∈ Ideal.span (Set.range f) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Ideal.sum_mem
  intro r _
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)

variable [IsDomain k]

/-- Division by the nine monic relations gives zero remainder for any polynomial
vanishing on all four parametrizations. -/
theorem divide {p : Poly k} (h : ∀ c, chart c p = 0) :
    ∃ g : Rel →₀ Poly k,
      p = Finsupp.linearCombination (Poly k) quadric g ∧
      ∀ r, lex.degree (quadric r * g r) ≼[lex] lex.degree p := by
  have hm (r : Rel) : IsUnit (lex.leadingCoeff (quadric r : Poly k)) := by
    rw [(monic r).leadingCoeff_eq_one]
    exact isUnit_one
  obtain ⟨g, rem, heq, hdeg, hrem⟩ := lex.div hm p
  have hmem : Finsupp.linearCombination (Poly k) quadric g ∈ quadrics k :=
    combination_mem quadric g
  have hzero : rem = 0 := by
    apply normal_zero
    · intro d hd r
      simpa [leading_degree] using hrem d hd r
    · intro c
      have hc := h c
      rw [heq, map_add, chart_mem hmem, zero_add] at hc
      exact hc
  exact ⟨g, by simpa [hzero] using heq, hdeg⟩

/-- An exact test for membership in the quadratic ideal. -/
theorem mem_quadrics_iff {p : Poly k} : p ∈ quadrics k ↔ ∀ c, chart c p = 0 := by
  refine ⟨chart_mem, fun h => ?_⟩
  obtain ⟨g, heq, _⟩ := divide h
  rw [heq]
  exact combination_mem quadric g

/-- Every nonzero member of the ideal has a leading monomial divisible by
one of the nine displayed leading monomials. -/
theorem leading_divides {p : Poly k} (h : p ∈ quadrics k) (hp : p ≠ 0) :
    ∃ r, exponent r ≤ lex.degree p := by
  obtain ⟨g, heq, hdeg⟩ := divide (chart_mem h)
  by_contra hn
  have hc : p.coeff (lex.degree p) ≠ 0 :=
    MonomialOrder.coeff_degree_ne_zero_iff.mpr hp
  apply hc
  conv_lhs => lhs; rw [heq]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro r hr
  have hg : g r ≠ 0 := Finsupp.mem_support_iff.mp hr
  have hd : lex.degree (quadric r * g r) ≺[lex] lex.degree p := by
    apply lt_of_le_of_ne (hdeg r)
    intro he
    have h' := lex.toSyn.injective he
    rw [MonomialOrder.degree_mul (monic r).ne_zero hg, leading_degree] at h'
    exact hn ⟨r, h' ▸ le_add_right (le_refl _)⟩
  rw [smul_eq_mul, mul_comm]
  exact MonomialOrder.coeff_eq_zero_of_lt hd

/-- The initial ideal is generated by exactly the nine indicated monomials. -/
theorem initial_ideal :
    Ideal.span (lex.leadingTerm '' (quadrics k : Set (Poly k))) =
      Ideal.span (Set.range (leadingMonomial (k := k))) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨p, h, rfl⟩
    by_cases hp : p = 0
    · simp [hp]
    obtain ⟨r, hr⟩ := leading_divides h hp
    let q : Poly k := monomial (lex.degree p - exponent r) (lex.leadingCoeff p)
    have hm : leadingMonomial r ∈ Ideal.span (Set.range (leadingMonomial (k := k))) :=
      Ideal.subset_span ⟨r, rfl⟩
    have he : q * leadingMonomial r = lex.leadingTerm p := by
      simp only [q, leadingMonomial, MonomialOrder.leadingTerm, monomial_mul_monomial,
        mul_one, tsub_add_cancel_of_le hr]
    exact he ▸ Ideal.mul_mem_left _ q hm
  · rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    rw [← leading_term]
    exact Ideal.subset_span ⟨quadric r, Ideal.subset_span ⟨r, rfl⟩, rfl⟩

/-- The initial ideal is itself radical. -/
theorem initial_radical :
    (Ideal.span (lex.leadingTerm '' (quadrics k : Set (Poly k)))).IsRadical := by
  rw [initial_ideal, Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro p hp
  let J := Ideal.span (Set.range (leadingMonomial (k := k)))
  have hm (r : Rel) : IsUnit (lex.leadingCoeff (leadingMonomial r : Poly k)) := by
    simp [leadingMonomial]
  obtain ⟨g, rem, heq, _, hn⟩ := lex.div hm p
  have hg : Finsupp.linearCombination (Poly k) leadingMonomial g ∈ J :=
    combination_mem leadingMonomial g
  suffices hzero : rem = 0 by
    simpa [heq, hzero] using hg
  by_contra hne
  have hrem : rem ^ 2 ∈ J := by
    rw [show rem = p - Finsupp.linearCombination (Poly k) leadingMonomial g by
        rw [heq, add_sub_cancel_left], sub_sq]
    exact J.add_mem (J.sub_mem hp (J.mul_mem_left _ hg)) (J.mul_mem_left _ hg)
  have hmem : rem ^ 2 ∈ Ideal.span
      ((fun d => monomial d (1 : k)) '' Set.range exponent) := by
    rw [← Set.range_comp]
    exact hrem
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_ideal_span_monomial_image.mp hmem _
    (MonomialOrder.degree_mem_support (m := lex) (pow_ne_zero 2 hne))
  rw [MonomialOrder.degree_pow] at hi
  apply hn _ (MonomialOrder.degree_mem_support (m := lex) hne) i
  classical
  simp [leadingMonomial, MonomialOrder.degree_monomial]
  intro j
  specialize hi j
  have hs := squarefree i j
  simp only [smul_apply, smul_eq_mul] at hi
  omega

theorem radical : (quadrics k).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro p hp
  rw [mem_quadrics_iff] at hp ⊢
  intro c
  simpa [map_pow, sq] using hp c

theorem quotient_reduced : IsReduced (Poly k ⧸ quadrics k) := by
  constructor
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, hn⟩ := hx
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (radical (k := k) ⟨n, hn⟩)

/-- The parametrizations give four prime ideals whose intersection is the quadratic ideal. -/
theorem components :
    quadrics k = ⨅ c, RingHom.ker (chart c : Poly k →+* Poly k) := by
  apply Ideal.ext
  intro p
  rw [mem_quadrics_iff, Ideal.mem_iInf]
  rfl

theorem component_prime (c : Chart) :
    (RingHom.ker (chart c : Poly k →+* Poly k)).IsPrime :=
  RingHom.ker_isPrime _

private noncomputable def separator : Chart → Poly k
  | .u => X .z
  | .v => X .w
  | .f => X .a * X .c
  | .h => X .b * X .d

omit [IsDomain k] in
private theorem separator_zero (c d : Chart) (h : c ≠ d) :
    chart c (separator d : Poly k) = 0 := by
  cases c <;> cases d <;> first | contradiction | simp [chart, parameters, separator]

private theorem separator_ne (c : Chart) :
    chart c (separator c : Poly k) ≠ 0 := by
  cases c <;> simp [chart, parameters, separator]

theorem components_distinct (c d : Chart) (h : c ≠ d) :
    RingHom.ker (chart c : Poly k →+* Poly k) ≠ RingHom.ker (chart d) := by
  intro he
  have hz : separator d ∈ RingHom.ker (chart c : Poly k →+* Poly k) :=
    RingHom.mem_ker.mpr (separator_zero c d h)
  rw [he] at hz
  exact separator_ne d (RingHom.mem_ker.mp hz)

/-- Each of the four prime kernels is a minimal prime over the nine quadrics. -/
theorem component_minimal (c : Chart) (P : Ideal (Poly k)) (hp : P.IsPrime)
    (hI : quadrics k ≤ P) (hP : P ≤ RingHom.ker (chart c)) :
    P = RingHom.ker (chart c) := by
  apply le_antisymm hP
  intro p h
  have hprod : p * separator c ∈ P := by
    apply hI
    rw [mem_quadrics_iff]
    intro d
    rw [map_mul]
    by_cases hd : d = c
    · subst d
      rw [RingHom.mem_ker.mp h, zero_mul]
    · rw [separator_zero d c hd, mul_zero]
  exact (hp.mem_or_mem hprod).resolve_right
    (fun hsep => separator_ne c (RingHom.mem_ker.mp (hP hsep)))

end StarExample.Initial
