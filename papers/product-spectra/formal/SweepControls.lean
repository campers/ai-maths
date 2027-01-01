module

public import SweepFull2

/-! Tests at the first quartic. The case p=5 uses y⁴=2 and x=3+y+2y². -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates

/-- Corrupt the orbit, the constant term, the residue and the linear coefficient
in turn. A missing residue survives the coverage check. -/
theorem controls :
    cycleTest 4 5 2 = true ∧ cycleTest 4 5 1 = false ∧
    checkOne Full2.coeffs 4 226773 5 2 562954248585216 = true ∧
    checkOne Full2.coeffs 4 226773 5 2 (562954248585216 + 65536) = false ∧
    checkOne Full2.coeffs 4 226773 5 2 (562954248585216 + 1) = false ∧
    checkOne Full2.coeffs 4 226773 5 2 (562954248585216 - 65536^2) = false ∧
    leftOver 0 1 [Full2.mask5] = 0 ∧ leftOver 0 1 [(5,17,unmarked 5 [])] = 1 ∧
    leftOver 6 5 [Full2.mask5] = 15 := by
  decide +kernel

end Sumsets.Spectra.IntegerFamily.Certificates
