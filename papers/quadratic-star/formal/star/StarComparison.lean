module

public import StarSym
public import StarGraded

/-! The starlike comparison, its reduction, and the counterexample.
The two identities characterizing the comparison hold for every element
of the quotient algebra, including elements outside degree one. -/

@[expose] public section
noncomputable section
namespace StarExample

variable (k : Type*) [CommRing k]

local instance : CommRing (B k) := inferInstance
local instance : Algebra k (B k) := inferInstance
local instance : CommRing (Rees k) := inferInstance
local instance : CommRing (G k) := inferInstance
local instance : CommRing (S k) := inferInstance

def starMap : S k →+* G k :=
  RingHom.liftOfSurjective (sigmaMap k) (sigma_surjective k)
    ⟨gammaMap k, by rw [sigma_kernel, gamma_kernel]; exact comparison⟩

theorem starMap_apply (f : F k) :
    starMap k (sigmaMap k f) = gammaMap k f :=
  RingHom.liftOfSurjective_comp_apply (sigmaMap k) (sigma_surjective k) _ f

def coeffClass : A k →+* G k :=
  ((project k).comp (rc k)).comp (first k).toRingHom

def diffClass (a : A k) : G k :=
  project k (rv k (second k a - first k a)
    (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a))

theorem starMap_base (a : A k) :
    starMap k (algebraMap (A k) (S k) a) = coeffClass k a := by
  induction a using ring_induction with
  | scal r =>
    rw [← sigma_C, starMap_apply]
    have h : raw k (MvPolynomial.C r) = rc k (algebraMap k (B k) r) :=
      MvPolynomial.eval₂Hom_C ..
    change project k (raw k _) = project k (rc k (first k _))
    rw [h, AlgHom.commutes]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul a i ha =>
    rw [map_mul, map_mul, map_mul, ha, ← sigma_base, starMap_apply]
    exact congrArg _ (congrArg (project k) (show raw k (base k i) = rc k (first k (xbar k i))
      from at_base ..))

theorem diffClass_add (a b : A k) :
    diffClass k (a + b) = diffClass k a + diffClass k b := by
  unfold diffClass
  rw [← map_add]
  apply congrArg (project k)
  apply Subtype.ext
  change Polynomial.monomial 1 _ = Polynomial.monomial 1 _ + Polynomial.monomial 1 _
  rw [map_add (second k), map_add (first k), add_sub_add_comm, map_add]

theorem diffClass_mul (a b : A k) :
    diffClass k (a * b) =
      coeffClass k a * diffClass k b + coeffClass k b * diffClass k a := by
  have he : project k (rc k (second k b)) = coeffClass k b := by
    change Ideal.Quotient.mk (special k) _ = Ideal.Quotient.mk (special k) _
    rw [Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem _ (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k b)
  rw [← he]
  change _ = project k (rc k (first k a)) * _ + _ * _
  unfold diffClass
  rw [← map_mul, ← map_mul, ← map_add]
  apply congrArg (project k)
  apply Subtype.ext
  change Polynomial.monomial 1 _ =
    Polynomial.C _ * Polynomial.monomial 1 _ + Polynomial.C _ * Polynomial.monomial 1 _
  rw [Polynomial.C_mul_monomial, Polynomial.C_mul_monomial, ← map_add, map_mul, map_mul]
  congr 1
  ring

theorem diffClass_scalar (r : k) :
    diffClass k (algebraMap k (A k) r) = 0 := by
  unfold diffClass
  rw [← map_zero (project k)]
  apply congrArg (project k)
  apply Subtype.ext
  change Polynomial.monomial 1 (second k (algebraMap k (A k) r) - first k (algebraMap k (A k) r)) = 0
  rw [AlgHom.commutes, AlgHom.commutes, sub_self, map_zero]

theorem starMap_diff (a : A k) :
    starMap k (sigmaD k a) = diffClass k a := by
  induction a using ring_induction with
  | scal r => simp [sigmaD, diffClass_scalar]
  | add a b ha hb =>
    rw [diffClass_add, show sigmaD k (a + b) = sigmaD k a + sigmaD k b by simp [sigmaD],
      map_add, ha, hb]
  | mul a i ha =>
    have prod (a b : A k) : sigmaD k (a * b) =
        algebraMap (A k) (S k) a * sigmaD k b + algebraMap (A k) (S k) b * sigmaD k a := by
      rw [sigmaD, Derivation.leibniz, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
      rfl
    have h : starMap k (sigmaD k (xbar k i)) = diffClass k (xbar k i) := by
      rw [← sigma_vel, starMap_apply]
      exact congrArg (project k) (show raw k (vel k i) = rv k _ (diff_mem k i) from at_vel ..)
    rw [prod, map_add, map_mul, map_mul, ha, h, starMap_base, starMap_base, diffClass_mul]


/-- Values on coefficients and differentials characterize the map uniquely. -/
theorem starMap_unique (f : S k →+* G k)
    (hc : ∀ a, f (algebraMap (A k) (S k) a) = coeffClass k a)
    (hd : ∀ a, f (sigmaD k a) = diffClass k a) : f = starMap k := by
  have eq : f.comp (sigmaMap k) = (starMap k).comp (sigmaMap k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, sigma_C, hc, starMap_base]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply]
      cases i with
      | base j =>
        rw [show MvPolynomial.X (.base j) = base k j from rfl, sigma_base, hc, starMap_base]
      | vel j =>
        rw [show MvPolynomial.X (.vel j) = vel k j from rfl, sigma_vel, hd, starMap_diff]
      | scale =>
        rw [show MvPolynomial.X .scale = scale k from rfl, sigma_scale, map_zero, map_zero]
  apply RingHom.ext
  intro a
  obtain ⟨p,rfl⟩ := sigma_surjective k a
  exact DFunLike.congr_fun eq p

/-- The map induced on reductions. -/
def reducedMap : (S k ⧸ nilradical (S k)) →+* G k ⧸ nilradical (G k) :=
  Ideal.quotientMap _ (starMap k) (by
    intro x hx
    exact mem_nilradical.mpr ((mem_nilradical.mp hx).map (starMap k)))

theorem starMap_surjective : Function.Surjective (starMap k) := by
  intro y
  obtain ⟨f,rfl⟩ := gamma_surjective k y
  exact ⟨sigmaMap k f, starMap_apply k f⟩

theorem starMap_nil (x : S k) :
    IsNilpotent (starMap k x) → IsNilpotent x := by
  obtain ⟨f,rfl⟩ := sigma_surjective k x
  rw [starMap_apply]
  rintro ⟨m,hm⟩
  have h : f ∈ (starIdeal k).radical := by
    rw [← gamma_kernel]
    exact ⟨m, RingHom.mem_ker.mpr (by rw [map_pow, hm])⟩
  rw [← same_radical, ← sigma_kernel] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← map_pow]; exact RingHom.mem_ker.mp hn⟩

theorem reduced_bijective : Function.Bijective (reducedMap k) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [reducedMap, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem, mem_nilradical, mem_nilradical]
    exact starMap_nil k a
  · intro y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,rfl⟩ := starMap_surjective k b
    exact ⟨Ideal.Quotient.mk _ a, Ideal.quotientMap_mk⟩

def witness : S k := sigmaMap k (obstruction k)

theorem obstruction_nonzero [Nontrivial k] : witness k ≠ 0 := by
  intro hn
  apply quartic_survives (R := k)
  rw [← sigma_kernel]
  exact RingHom.mem_ker.mpr hn

theorem obstruction_square : witness k ^ 2 = 0 := by
  rw [witness, ← map_pow, ← RingHom.mem_ker, sigma_kernel]
  exact square_mem

theorem obstruction_zero : starMap k (witness k) = 0 := by
  rw [witness, starMap_apply, ← RingHom.mem_ker, gamma_kernel]
  exact quartic_mem

theorem starMap_not_injective [Nontrivial k] : ¬ Function.Injective (starMap k) :=
  fun hi => obstruction_nonzero k (hi ((obstruction_zero k).trans (map_zero _).symm))

theorem homogeneous (r : Rel) : MvPolynomial.IsHomogeneous (Initial.quadric r : Initial.Poly k) 2 := by
  have h (i j : Coord) := (MvPolynomial.isHomogeneous_X k i).mul (MvPolynomial.isHomogeneous_X k j)
  cases r <;> first | exact h _ _ | exact (h _ _).sub (h _ _)

/-- Counterexample to Simis–Ramos, Conjecture 11.2.15.
The quotient is reduced, the homogeneous quadrics generate the initial
ideal by their leading terms, and the comparison is an isomorphism
after reduction but is not injective. -/
theorem quadratic_counterexample (K : Type*) [Field K] :
    IsReduced (A K) ∧
    (∀ r, MvPolynomial.IsHomogeneous (Initial.quadric r : Initial.Poly K) 2) ∧
    Ideal.span (Initial.lex.leadingTerm '' (Initial.quadrics K : Set (Initial.Poly K))) =
      Ideal.span (Set.range (fun r => Initial.lex.leadingTerm (Initial.quadric r : Initial.Poly K))) ∧
    Function.Surjective (starMap K) ∧ Function.Bijective (reducedMap K) ∧
    ¬ Function.Injective (starMap K) ∧
    witness K ≠ 0 ∧ witness K ^ 2 = 0 ∧ starMap K (witness K) = 0 := by
  refine ⟨Initial.quotient_reduced, homogeneous K, ?_, starMap_surjective K, reduced_bijective K,
    starMap_not_injective K, obstruction_nonzero K, obstruction_square K, obstruction_zero K⟩
  simp only [Initial.initial_ideal, Initial.leading_term]

end StarExample
