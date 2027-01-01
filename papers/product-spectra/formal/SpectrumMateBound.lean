module

public import SpectrumQuadraticMate

/-! Bound the rational coefficients of a quadratic in one number field, then use rational Northcott. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height NumberField

theorem cast_bound {K : Type*} [Field K] [NumberField K]
    {B : ℝ} {t : K} {q : ℚ} (h : t = q) (ht : logHeight₁ t ≤ B*wt K) :
    logHeight₁ q ≤ B := by
  rw [h,cast_log] at ht
  exact (mul_le_mul_iff_left₀ (by exact_mod_cast totalWeight_pos K : 0 < wt K)).mp ht

theorem mate_bound {p : ℚ[X]} {z : ℂ} {B : ℝ} (h : BoundedBy B p)
    (hp : p ≠ 0) (hz : aeval z p = 0) (hd : (minpoly ℚ z).natDegree ≤ 2) :
    ∃ b c : ℚ, logHeight₁ b ≤ 1+2*B ∧ logHeight₁ c ≤ 2*B ∧ z^2-b*z+c = 0 := by
  obtain ⟨w,b,c,hw,hb,hc⟩ := mate hp hz hd
  obtain ⟨K,_,x,y,hx,hy,h₁,h₂⟩ := joint h hp hz hw
  have hb' : x+y = (b:K) := by
    apply K.val.injective
    change K.val (x+y) = K.val (b:K)
    rw [map_add,hx,hy,map_ratCast]
    exact hb
  have hc' : x*y = (c:K) := by
    apply K.val.injective
    change K.val (x*y) = K.val (c:K)
    rw [map_mul,hx,hy,map_ratCast]
    exact hc
  refine ⟨b,c,cast_bound hb' ?_,cast_bound hc' ?_,?_⟩
  · linarith only [addH x y,h₁,h₂]
  · linarith only [logHeight₁_mul_le x y,h₁,h₂]
  rw [← hb,← hc]
  ring

theorem finite_quadratics (B : ℝ) :
    {z : ℂ | ∃ b c : ℚ, logHeight₁ b ≤ 1+2*B ∧ logHeight₁ c ≤ 2*B ∧ z^2-b*z+c = 0}.Finite := by
  let R (b c : ℚ) := {z : ℂ | z^2-b*z+c = 0}
  have hs (b c : ℚ) : (R b c).Finite := by
    let p : ℂ[X] := X^2-C (b:ℂ)*X+C (c:ℂ)
    have hp : p ≠ 0 := by
      intro he
      have h₂ := congrArg (fun q : ℂ[X] => q.coeff 2) he
      norm_num [p,coeff_C_mul_X,coeff_C,coeff_X_pow] at h₂
    refine p.roots.toFinset.finite_toSet.subset ?_
    intro z hz
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp]
    simpa [IsRoot,p,R] using hz
  have hf := finite_setOfPred_logHeight₁_le ℚ (1+2*B)
  have hg := finite_setOfPred_logHeight₁_le ℚ (2*B)
  refine (hf.biUnion (t:=fun b => ⋃ c : {c : ℚ | logHeight₁ c ≤ 2*B}, R b c.val)
    (fun b _ => ?_)).subset ?_
  · let : Finite {c : ℚ | logHeight₁ c ≤ 2*B} := hg
    exact finite_iUnion fun c => hs b c.val
  rintro z ⟨b,c,hb,hc,hz⟩
  exact mem_biUnion hb (mem_iUnion.mpr ⟨⟨c,hc⟩,hz⟩)

theorem small_roots : SmallRoots := by
  obtain ⟨B,hB⟩ := uniform_height
  refine (finite_quadratics B).subset ?_
  rintro z ⟨hd,N,m,h,a,b,r,hb,he⟩
  have hp := degree_eq h.2.1 (h.cap rfl) hb
  have hu := h.2.1
  exact mate_bound (hB N m h a b r hb) (ne_zero_of_natDegree_gt (n:=0) (by omega)) he hd

end Sumsets.Spectra.IntegerFamily.AllRoots
