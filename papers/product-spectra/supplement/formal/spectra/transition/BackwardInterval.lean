module

public import BackwardPrice

/-! The crossing parameter covers the full closed interval, so the product is a continuous function there. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Inverse
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c N : ℝ} {n i : ℕ}

theorem arc (hc : c ∈ rangeC) (hn : 1 ≤ n) (ht : θ ∈ unit) :
    Cross c (delta (n+1) θ c) θ (n+1) :=
  cross hc ht (by omega) (Or.inl (by omega))

theorem within (hc : c ∈ rangeC) (hn : 1 ≤ n) (ht : θ ∈ unit) :
    delta (n+1) θ c ∈ Icc (δ n c) (δ (n+1) c) := by
  rw [endpoint hc hn,endpoint hc (by omega),← delta_zero hc hn]
  exact ⟨(arc hc hn ht).order (arc hc hn zero_param) le_rfl ht.1,
    (arc hc hn full_param).order (arc hc hn ht) le_rfl ht.2⟩

theorem along (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    ContinuousOn (fun θ => delta (n+1) θ c) unit :=
  cont_delta continuousOn_const continuousOn_id (fun _ _ => hc) (fun _ h => h)
    (by omega) (fun _ _ => Or.inl (by omega))

theorem covered (hc : c ∈ rangeC) (hn : 1 ≤ n) (hd : d ∈ Icc (δ n c) (δ (n+1) c)) :
    ∃ θ ∈ unit, delta (n+1) θ c = d := by
  rw [endpoint hc hn,endpoint hc (by omega),← delta_zero hc hn] at hd
  exact intermediate_value_Icc zero_le_one (along hc hn) hd

theorem increasing (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    StrictMonoOn (B n c) (Icc (δ n c) (δ (n+1) c)) := by
  intro d hd e he h
  obtain ⟨θ,hθ,rfl⟩ := covered hc hn hd
  obtain ⟨φ,hφ,rfl⟩ := covered hc hn he
  exact price_lt (arc hc hn hθ) (arc hc hn hφ) h

theorem continuous (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    ContinuousOn (B n c) (Icc (δ n c) (δ (n+1) c)) := by
  let J := Icc (δ n c) (δ (n+1) c)
  let f : unit → J := fun t => ⟨_,within hc hn t.2⟩
  have hf : Continuous f := (along hc hn).domRestrict.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨θ,hθ,ht⟩ := covered hc hn x.2
    exact ⟨⟨θ,hθ⟩,Subtype.ext ht⟩
  have ht : ContinuousOn (fun θ => elapsed (n+1) θ c) unit :=
    cont_elapsed continuousOn_const continuousOn_id (fun _ _ => hc) (fun _ h => h)
      (by omega) (fun _ _ => Or.inl (by omega))
  have : CompactSpace unit := compactSpace_Icc _ _
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.mpr
  apply ht.domRestrict.congr
  intro θ
  exact (price (arc hc hn θ.2)).symm

theorem ends (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    B n c (δ n c) = second.ell*P n c ∧ B n c (δ (n+1) c) = P (n+1) c := by
  rw [endpoint hc hn,endpoint hc (by omega),product_time hc hn,product_time hc (by omega),
    ← delta_zero hc hn,← elapsed_zero hc hn]
  exact ⟨price (arc hc hn zero_param),price (arc hc hn full_param)⟩

end Sumsets.Spectra.IntegerFamily.Inverse
