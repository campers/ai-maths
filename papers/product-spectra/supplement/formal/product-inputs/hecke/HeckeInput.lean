import SpectrumHilbertQuestion
import GaussianModel.Foundations.Statement.CriticalLine

/-! Specialization of the GLn critical-line statement to the number-field input. -/
noncomputable section

open NumberField Filter Topology GaussianFoundations.Statement

namespace Sumsets.Spectra.IntegerFamily.Distribution.HeckeInput

variable (K : Type) [Field K] [NumberField K]

open Classical in
def trivialIdeal : Hecke K where
  χ := {
    toFun := fun J => if J = ⊥ then 0 else 1
    map_zero' := by simp
    map_one' := by simp [Ideal.one_eq_top]
    map_mul' := by
      intro A B
      simp only [← Ideal.zero_eq_bot, mul_eq_zero]
      split_ifs <;> simp_all }
  𝔪 := 1
  ne_bot := by simp
  norm_eq := by
    intro J h _
    change ‖(if J = ⊥ then (0:ℂ) else 1)‖ = 1
    simp [h]
  eq_zero := fun _ h => (h isCoprime_one_right).elim
  t := fun _ => 0
  n := fun _ => 0
  principal := by
    intro a h _
    simp [h]

open Classical in
theorem value (J : Ideal (𝓞 K)) :
    (trivialIdeal K).χ J = if J.absNorm = 0 then 0 else 1 := by
  simp [trivialIdeal,Ideal.absNorm_eq_zero_iff]

theorem not_power {s : ℂ} (hs : s.re < 1) : ¬(trivialIdeal K).IsPower (s - 1) := by
  let J := Ideal.span {((2 : ℕ) : 𝓞 K)}
  have hJ : 1 < J.absNorm := by
    unfold J
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
    exact one_lt_pow₀ (by decide) Module.finrank_pos.ne'
  have hn : 0 < J.absNorm := Nat.zero_lt_one.trans hJ
  have hbot : J ≠ ⊥ := fun h => hn.ne' (Ideal.absNorm_eq_zero_iff.mpr h)
  intro h
  have he := congrArg norm (h J hbot isCoprime_one_right)
  rw [value,ite_eq_right hn.ne',norm_one,Complex.norm_natCast_cpow_of_pos hn] at he
  exact (Real.rpow_lt_one_of_one_lt_of_neg
    (show (1:ℝ) < J.absNorm by exact_mod_cast hJ)
    (show (s - 1).re < 0 by simpa using sub_neg.mpr hs)).ne he.symm

variable {K}

theorem series {L : ℂ → ℂ} (h : (trivialIdeal K).IsHeckeLFunction L)
    {s : ℂ} (hs : 1 < s.re) : L s = NumberField.dedekindZeta K s := by
  have grouped := (h.hasSum s hs).tsum_fiberwise (fun J => J.absNorm)
  rw [← grouped.tsum_eq,NumberField.dedekindZeta,LSeries]
  refine tsum_congr fun n => ?_
  let V := {J : Ideal (𝓞 K) // J.absNorm = n}
  have point (J : V) :
      (trivialIdeal K).χ J.1 / (J.1.absNorm : ℂ) ^ s =
        (if n = 0 then 0 else 1) / (n : ℂ) ^ s := by
    rw [value, J.2]
  change (∑' J : V, (trivialIdeal K).χ J.1 / (J.1.absNorm : ℂ) ^ s) =
    if n = 0 then 0 else (Nat.card V : ℂ) / (n : ℂ) ^ s
  simp_rw [point]
  rw [tsum_const]
  by_cases hz : n = 0 <;> simp [hz,nsmul_eq_mul,div_eq_mul_inv]

theorem same_value {L Z : ℂ → ℂ} (h : (trivialIdeal K).IsHeckeLFunction L)
    (hc : continuation K Z) {s : ℂ} (hs : s.re < 1) : L s = Z s := by
  have ha := hc.1.analyticOnNhd isOpen_compl_singleton
  have hm : MeromorphicOn (L - Z) {1}ᶜ :=
    MeromorphicOn.sub (fun t _ => h.meromorphic t (Set.mem_univ _))
      (fun t ht => (ha t ht).meromorphicAt)
  have hv : meromorphicOrderAt (L - Z) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have h₂ : ∀ᶠ t : ℂ in 𝓝 2, 1 < t.re :=
      (Complex.isOpen_re_gt 1).mem_nhds (by norm_num)
    filter_upwards [h₂.filter_mono nhdsWithin_le_nhds] with t ht
    exact sub_eq_zero.mpr ((series h ht).trans (hc.2 t ht).symm)
  have hs₁ : s ∈ ({1} : Set ℂ)ᶜ := by
    rw [Set.mem_compl_singleton_iff]
    rintro rfl
    simp at hs
  have hzero := hm.meromorphicOrderAt_eq_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
    (by norm_num : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ) hs₁ hv
  have he : L =ᶠ[𝓝[≠] s] Z := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hzero] with t ht
    exact sub_eq_zero.mp ht
  exact tendsto_nhds_unique
    ((h.analytic s (not_power K hs)).continuousAt.continuousWithinAt.congr' he)
    (ha s hs₁).continuousAt.continuousWithinAt

theorem of_critical_line (line : ∀ (F : Type) [Field F] [NumberField F], CriticalLine F) :
    ∀ d, boundedGRH d := by
  intro _ F _ _ _ Z hZ s hs ht hz
  obtain ⟨L,hL,critical⟩ := (line F).strip (trivialIdeal F)
  exact critical s hs (not_power F ht) ((same_value hL hZ ht).trans hz)

#print axioms of_critical_line

end Sumsets.Spectra.IntegerFamily.Distribution.HeckeInput
