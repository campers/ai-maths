import ProductStatement
import ProductApplication
import BackwardIndex
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

namespace Sumsets.Spectra.IntegerFamily.Distribution

theorem with_hilbert (h : Hilbert) : Paper := by
  have result : Full := apply_inputs h
    (fun _ K _ _ _ => OAI.NumberTheory.ERH.extended_riemann_hypothesis K)
  exact ⟨result,Inverse.proposition_eight,Inverse.index_count result.2.1⟩

#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms with_hilbert

end Sumsets.Spectra.IntegerFamily.Distribution
