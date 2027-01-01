"""Compare a checked solution export with an isolated statement and controls.

The temporary challenge asks the comparator to justify a single axiom.
It is never an input to the proof build. No proof file enters this build.
"""

from argparse import ArgumentParser
import json
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
QUESTIONS = ("SumsetQuestion", "SumsetCriterion", "ProductQuestion", "ProductRateQuestion",
             "ProductFibreQuestion", "SpectrumQuestion", "SpectrumPlan", "SpectrumVariational",
             "SpectrumFormula", "SpectrumPairQuestion", "SpectrumDuo",
             "SpectrumRationalQuestion", "SpectrumDecision", "SpectrumListQuestion",
             "SpectrumTestQuestion", "SpectrumBandQuestion", "SpectrumSemiQuestion",
             "SpectrumAlgebraicQuestion", "SpectrumPassQuestion",
             "SpectrumQuadraticQuestion", "SpectrumPartnersQuestion",
             "SpectrumPencilQuestion", "SpectrumAllQuestion", "SpectrumFiniteQuestion",
             "SpectrumDriveQuestion", "SpectrumExceptionQuestion", "SpectrumTailQuestion",
             "SpectrumShapeQuestion", "SpectrumEliminateQuestion",
             "SpectrumGrowthQuestion", "SpectrumSharpQuestion", "SpectrumMainQuestion",
             "SpectrumHilbertQuestion", "SpectrumDistributionQuestion", "SpectrumPlaneQuestion",
             "SpectrumPlaneBoundsQuestion", "SpectrumExactQuestion", "SpectrumEveryBandQuestion",
             "SpectrumHeightsQuestion", "SpectrumSevenQuestion",
             "SpectrumIntervalQuestion", "SpectrumWidthQuestion", "SpectrumWidthCountQuestion",
             "SpectrumDistributionWindowsQuestion", "SpectrumOscillationQuestion")
TARGET = "Sumsets.Spectra.spectrum_results"
TYPE = "OneValue ∧ RationalOne ∧ CommonSlope ∧ PairTest ∧ Realisation ∧ DimensionLower ∧ LocalLower ∧ Variational ∧ JointExample ∧ Duo.PairFormula ∧ Duo.PairRational ∧ Duo.Evaluation ∧ Duo.Decision ∧ Many.VisitLimits ∧ Many.Counts ∧ Many.FiniteTest ∧ Bands.Gaps ∧ Alg.Persistence ∧ Alg.AlgebraicDimension ∧ Three.Criterion ∧ Degrees.Quadratics ∧ Degrees.PartnerRule ∧ Degrees.FamilyLink ∧ Degrees.PartnerDegrees ∧ Pencil.LargePrimes ∧ Pencil.Dense ∧ AllDegrees.Reduced ∧ AllDegrees.DenseDegrees ∧ AllDegrees.EveryDegree ∧ Finite.TheoremOne ∧ Three.Interpolation ∧ IntegerFamily.Exception ∧ IntegerFamily.AllReal ∧ IntegerFamily.Increasing ∧ IntegerFamily.PowerLaw ∧ IntegerFamily.Upper ∧ IntegerFamily.Growth ∧ IntegerFamily.Sharp ∧ IntegerFamily.Unconditional ∧ IntegerFamily.Distribution.Generic ∧ IntegerFamily.Distribution.InputSize ∧ IntegerFamily.Distribution.drops 152772 ∧ IntegerFamily.Distribution.Conditional ∧ IntegerFamily.Progression.ExactBands ∧ IntegerFamily.Progression.EveryBand ∧ IntegerFamily.AllRoots.UniformHeight ∧ IntegerFamily.AllRoots.SmallRoots ∧ IntegerFamily.AllRoots.SmallExceptions ∧ IntegerFamily.AllRoots.LargeFactors ∧ IntegerFamily.AllRoots.SevenClasses ∧ IntegerFamily.AllRoots.SevenCount ∧ IntegerFamily.Intervals.TwoIntervals ∧ IntegerFamily.Intervals.EndpointLaw ∧ IntegerFamily.Intervals.WidthLaw ∧ IntegerFamily.Intervals.WidthCount ∧ IntegerFamily.Intervals.TransitionCount ∧ IntegerFamily.Intervals.Oscillation"
IRRELEVANT = ("A * B * C = {z | z ≠ 0}", "A * B * C = univ")
CONTROLS = [
    ("IsLUB (RationalOrders x) r", "r ∈ RationalOrders x"),
    ("(q.den : ℝ) < X", "(q.den : ℝ) ≤ X"),
    ("∀ᶠ X : ℝ in atTop", "∃ᶠ X : ℝ in atTop"),
    ("uniformOrder z (1+x)", "uniformOrder z x"),
    ("μH[d] (U n) = ∞", "μH[d] (U n) = 0"),
    ("a*(T-1)/(T-x-a)", "a*(T-1)/(T-x)"),
    ("(2-cost x a T)/(1+T)", "(2-cost x a T)/T"),
    ("f z x = a x", "f z x ≤ a x"),
    ("f z x = a ∧ f z y = b", "f z x = a ∨ f z y = b"),
    ("(1-b)/y ≤ (1-a)/x ∧ b/(W-y) ≤ a/(W-x))", "(1-b)/y < (1-a)/x ∧ b/(W-y) ≤ a/(W-x))"),
    ("S.Nonempty ∨ t = 0", "S.Nonempty ∧ t = 0"),
    ("∀ b < a, ∀ᶠ n in atTop", "∀ b < a, ∃ᶠ n in atTop"),
    ("b < v n", "b ≤ v n"),
    ("∀ n, S (n+1)*L n = S n + T n - 1", "∀ n, S (n+1)*L n = S n + T n + 1"),
    ("max (U n) (T n-x)", "min (U n) (T n-x)"),
    ("(2-S n)/(1+T n)", "(2-S n)/(2+T n)"),
    ("∀ n, l ≤ T n ∧ T n ≤ L n)", "∀ n, l ≤ T n ∧ L n ≤ T n)"),
    ("U 0 = 0 ∧ Scores", "U 0 = 1 ∧ Scores"),
    ("0 < d ∧ ∀ v w : ℝ", "0 ≤ d ∧ ∀ v w : ℝ"),
    ("(levels W I a ∩ Ioo v w).Nonempty", "(levels W I a ∩ Icc v w).Nonempty"),
    ("(∀ᶠ n in atTop, d ≤ rate T S n)", "(∃ᶠ n in atTop, d ≤ rate T S n)"),
    ("x ∈ I ∧ 1 ≤ x ∧ x < W", "x ∈ I ∧ 1 ≤ x ∧ x ≤ W"),
    ("∀ y ∈ I, x ≤ y", "∀ y ∈ I, y ≤ x"),
    ("(levels W I a).Nonempty ↔ (Rates W I a).Nonempty", "(levels W I a).Nonempty → (Rates W I a).Nonempty"),
    ("dimH (levels W I a) = ⨆ d", "dimH (levels W I a) ≤ ⨆ d"),
    ("size (two 4 2 3 (3/7) (1/6)) (23/99) ∧", "size (two 4 2 3 (3/7) (1/6)) (13/55) ∧"),
    ("size (one 4 3 (1/6)) (7/25)", "size (one 4 3 (1/6)) (23/99)"),
    ("∩ Ioo v w) (23/99)", "∩ Ioo v w) (7/25)"),
    ("max (a*history", "min (a*history"),
    ("(x-1+a)*∑", "(x-1-a)*∑"),
    ("sSup (Set.range (partialCost", "sInf (Set.range (partialCost"),
    (":= x+a+a*(x-1+a)/(g-a)", ":= x+a+a*(x-1+a)/(g+a)"),
    ("min (value x a W)", "max (value x a W)"),
    ("b = 0 ∨ a*ratHistory", "b = 0 ∧ a*ratHistory"),
    ("(∃ n, ready W x y a b n)", "(∀ n, ready W x y a b n)"),
    ("if a = 0 then 2/(1+W)", "if a = 0 then 1/(1+W)"),
    ("⌈a/((y-1)*b)⌉₊", "⌈a/((y+1)*b)⌉₊"),
    ("if a*c ≤ b then", "if a*c ≥ b then"),
    ("p+(x-1+a)*v", "p+(x-1-a)*v"),
    ("if valid W x y a b then", "if ¬ valid W x y a b then"),
    ("solve W x y a b = none ↔ ¬", "solve W x y a b = none ↔ "),
    ("cap : ∀ i ∈ I, i < W ∧ 0 ≤ a i ∧ a i ≤ (W-i)/W", "cap : ∀ i ∈ I, i < W ∧ 0 ≤ a i ∧ a i < (W-i)/W"),
    ("D.E.Nonempty ∧ ENNReal.ofReal d ≤ dimH D.E", "D.E.Nonempty ∧ ENNReal.ofReal d < dimH D.E"),
    ("D.x + D.a D.x * L n ≤ T n", "D.x + D.a D.x * L n < T n"),
    ("D.a i*t ≤ t-i ∧ d ≤ value", "D.a i*t ≤ t-i ∧ d < value"),
    ("(D.base+D.W-1)/D.W*r", "(D.base+D.W+1)/D.W*r"),
    ("c ≤ b ∧ D.growth*P.p", "c < b ∧ D.growth*P.p"),
    ("b ≤ R.p ∧", "b < R.p ∧"),
    ("P.J+d*(P.p+b) ≤ 2*P.p", "P.J+d*(P.p+b) < 2*P.p"),
    ("R.V i = max (P.V i) (b-i*P.p)", "R.V i = min (P.V i) (b-i*P.p)"),
    ("B.V j = D.a j", "B.V j ≥ D.a j"),
    ("D.a i * Q.p ≤ D.M i) ∧", "D.a i * Q.p ≤ 1) ∧"),
    ("Q.J ≤ (2-d*(1+t))*Q.p", "Q.J < (2-d*(1+t))*Q.p"),
    ("D.growth^(m-1)*cut D j", "D.growth^m*cut D j"),
    ("D.AtLeast d ↔ Test D d", "D.AtLeast d → Test D d"),
    ("f z 3 = c/2 ∧ f z 4 = c/3", "f z 3 = c/3 ∧ f z 4 = c/2"),
    ("t = 5/4 ∨", "t = 4/5 ∨"),
    ("(3:ℝ)^k ≤ t ∧ t ≤", "(3:ℝ)^k < t ∧ t ≤"),
    ("t ≤ (13*3^k-3)/8", "t ≤ (13*3^k+3)/8"),
    ("pairs (1/t) ↔ 5/4 ≤ t", "pairs (1/t) ↔ 5/4 < t"),
    ("pairs (1/t) ∧ ¬ (triple", "pairs (1/t) ∧ (triple"),
    ("f z 3 = u 1 ∧ f z 4 = u 2", "f z 3 = u 2 ∧ f z 4 = u 1"),
    ("∧ ¬ Semialgebraic region", "∧ Semialgebraic region"),
    ("∃ q : ℚ, (q:ℝ) = x", "∃ q : ℚ, (q:ℝ) ≤ x"),
    ("1 < W → Rational W", "1 ≤ W → Rational W"),
    ("1 < W → Rational W → ∀ (I : Set ℝ) (a : ℝ → ℝ), I.Finite →", "1 < W → Rational W → ∀ (I : Set ℝ) (a : ℝ → ℝ), I.Infinite →"),
    ("Rational i ∧ Rational (a i)", "Rational i ∨ Rational (a i)"),
    ("IsAlgebraic ℚ (dimH (levels W I a)).toReal", "Transcendental ℚ (dimH (levels W I a)).toReal"),
    ("0 < d → Transcendental ℚ d", "0 < d → IsAlgebraic ℚ d"),
    ("∀ᶠ y in 𝓝 d, Test D y", "∃ᶠ y in 𝓝 d, Test D y"),
    ("1/30, 53/60", "1/31, 53/60"),
    ("1/232, 777/190", "1/232, 779/190"),
    ("F.a+(s d k+F.x-1)", "F.a+(s d k+F.x+1)"),
    ("P d k * F.len", "P d k + F.len"),
    ("1+(F.t d n-1)/F.s", "1+(F.t d n+1)/F.s"),
    ("f v F.z = c", "f v F.z ≤ c"),
    ("F = Family.first ∨ F = Family.second", "F = Family.first ∧ F = Family.second"),
    ("F.t d n ≤ F.z+1/40", "F.t d n ≤ F.z+1/41"),
    ("(F.t d n-F.z)/F.R d n", "(F.t d n-F.z)*F.R d n"),
    ("F.P d n ≤ F.g/c", "F.P d n < F.g/c"),
    ("F.g/c ≤ F.ell * F.P d n", "F.g/c < F.ell * F.P d n"),
    ("F.g/c < F.R d n * F.P d n", "F.g/c ≤ F.R d n * F.P d n"),
    ("Window F d c n →\n    (F.E c).Nonempty ∧ dimH (F.E c) = ENNReal.ofReal d", "Window F d c n →\n    (F.E c).Nonempty ∧ dimH (F.E c) ≥ ENNReal.ofReal d"),
    ("a*d^2-b*d+k = 0", "a*d^2-b*d+k = 1"),
    ("Irrational d ∧ (minpoly ℚ d).natDegree = 2", "Irrational d ∧ (minpoly ℚ d).natDegree = 1"),
    ("dimH (E ∩ Ioo r s) = ENNReal.ofReal d", "dimH (E ∩ Ioo r s) < ENNReal.ofReal d"),
    ("first.E (11/2000)", "first.E (11/2001)"),
    ("second.E (36/(72801-6))", "second.E (36/(72800-6))"),
    ("r ≤ u ∧ z ∈ Exact r * Exact u", "r < u ∧ z ∈ Exact r * Exact u"),
    ("partners z r = Ici r", "partners z r = Ioi r"),
    ("r+r^2/uniformOrder z r", "r+r/uniformOrder z r"),
    ("IsGreatest (partners z t) w", "IsLeast (partners z t) w"),
    ("ends 6 4 5 6 68 2905 N = second.E", "ends 6 4 5 6 68 2906 N = second.E"),
    ("(ends 6 4 5 6 68 2905 72801)", "(ends 6 4 5 6 68 2905 72802)"),
    ("V.natDegree < U.natDegree", "V.natDegree ≤ U.natDegree"),
    ("∀ᶠ p : ℕ in atTop, p.Prime", "∃ᶠ p : ℕ in atTop, p.Prime"),
    ("C (p:ℤ)*U+V", "C (p:ℤ)*U-V"),
    ("(c:ℝ) ∈ Ioo l u", "(c:ℝ) ∈ Icc l u"),
    ("Irreducible (U-C c*V)", "Irreducible (U+C c*V)"),
    ("(U-C c*V).natDegree = max", "(U-C c*V).natDegree < max"),
    ("(C 53, C 60)", "(C 53, C 61)"),
    ("C 2*(C 2*q-p)-C 2*X*p", "C 2*(C 2*q-p)+C 2*X*p"),
    ("(1+X)*Z n-C (13/4)", "(1+X)*Z n-C (13/5)"),
    ("B n*Z n", "A n*Z n"),
    ("IsCoprime (U n) (V n)", "¬IsCoprime (U n) (V n)"),
    ("(V n).natDegree = n+1", "(V n).natDegree = n"),
    ("0 < c ∧ (first.E c).Nonempty", "0 ≤ c ∧ (first.E c).Nonempty"),
    ("(minpoly ℚ (dimH (first.E c)).toReal).natDegree = k", "(minpoly ℚ (dimH (first.E c)).toReal).natDegree ≤ k"),
    ("dimH (first.E c ∩ Ioo r s) = dimH", "dimH (first.E c ∩ Ioo r s) ≥ dimH"),
    ("0 < k → ∃ c : ℚ, Realises k c", "1 < k → ∃ c : ℚ, Realises k c"),
    ("0 < k → ∃ l u : ℝ, 0 < l ∧ l < u", "0 < k → ∃ l u : ℝ, 0 < l ∧ l ≤ u"),
    ("l ≤ a → a < b → b ≤ u", "l ≤ a → a ≤ b → b ≤ u"),
    ("(c:ℝ) ∈ Ioo a b ∧ Realises", "(c:ℝ) ∈ Icc a b ∧ Realises"),
    ("(1/cut D i-1)/(D.growth-1)", "(1/cut D i-1)/(D.growth+1)"),
    ("⟨t,P.J+b-P.p,fun i", "⟨t,P.J+b+P.p,fun i"),
    ("b ≤ t ∧ D.growth * P.p", "b < t ∧ D.growth * P.p"),
    ("K (advance Q b t)", "K (advance Q t b)"),
    ("D.a i*Q.p ≤ D.M i", "D.a i*Q.p < D.M i"),
    ("m ≤ limit D j + 1", "m ≤ limit D j + 2"),
    ("∃ n ≤ limit D i", "∃ n < limit D i"),
    ("D.a j = B.V j", "D.a j ≤ B.V j"),
    ("(∀ i ∈ I, a i = 0) ∧ d ≤ 2/(1+W)", "(∀ i ∈ I, a i = 0) ∧ d < 2/(1+W)"),
    ("∀ d : ℝ, 0 ≤ d →\n      (((levels W I a)", "∀ d : ℝ, 0 < d →\n      (((levels W I a)"),
    ("dimH (levels W I a ∩ Ioo l u)) ↔ accepts", "dimH (levels W I a ∩ Ioo l u)) → accepts"),
    ("I.ncard ≤ 2 →", "I.ncard ≤ 3 →"),
    ("Alg.Rational (dimH (levels W I a)).toReal", "¬ Alg.Rational (dimH (levels W I a)).toReal"),
    ("θ * (F.t d 0 - F.u)", "θ * (F.t d 0 + F.u)"),
    ("if k = 0 then F.headRatio d θ else (2-w)", "if k = 1 then F.headRatio d θ else (2-w)"),
    ("Q k * F.len (F.T", "Q k + F.len (F.T"),
    ("θ = 1 then F.ell else 1", "θ = 1 then F.ell else 2"),
    ("θ ∈ Ioc 0 1", "θ ∈ Icc 0 1"),
    ("F.g/c ≤ F.factor θ", "F.g/c < F.factor θ"),
    ("F.g/c < F.endRatio", "F.g/c ≤ F.endRatio"),
    ("let E := ends 6 4 5 6 68 2905 152772", "let E := ends 6 4 5 6 68 2905 152773"),
    ("E.Nonempty ∧ dimH E = ENNReal.ofReal (670397/3323309)", "E.Nonempty ∧ dimH E = ENNReal.ofReal (670398/3323309)"),
    ("(minpoly ℚ (dimH E).toReal).natDegree = 1", "(minpoly ℚ (dimH E).toReal).natDegree = 2"),
    ("cOf (N : ℝ) := 36/(N-6)", "cOf (N : ℝ) := 35/(N-6)"),
    ("Drive second d (cOf N)", "Drive first d (cOf N)"),
    ("∀ N : ℝ, 66822 ≤ N →\n    (fibre N).Nonempty", "∀ N : ℝ, 66822 < N →\n    (fibre N).Nonempty"),
    ("Selected N d ↔ d = dim N", "Selected N d → d = dim N"),
    ("dim N ∈ Ioo second.low second.D", "dim N ∈ Icc second.low second.D"),
    ("rho : ℝ := 446120/142623", "rho : ℝ := 446119/142623"),
    ("Real.log rho/Real.log (414/95)", "Real.log rho/Real.log (414/94)"),
    ("StrictMonoOn dim (Ici 66822)", "MonotoneOn dim (Ici 66822)"),
    ("ContinuousOn dim (Ici 66822)", "ContinuousOn dim (Ioi 66822)"),
    ("0 < L ∧ 0 < U ∧ ∀ N : ℝ", "0 ≤ L ∧ 0 < U ∧ ∀ N : ℝ"),
    ("L ≤ (65455/308473-dim N)*N^gamma", "L ≤ (65456/308473-dim N)*N^gamma"),
    ("(65455/308473-dim N)*N^gamma ≤ U", "(65455/308473-dim N)*N^gamma < U"),
    ("7-8*(d/(1-d))", "7-9*(d/(1-d))"),
    ("(q-p,(X-C 15)*p+(X+1)*q)", "(q+p,(X-C 15)*p+(X+1)*q)"),
    ("4*16^n*(7452/11)*c", "4*16^n*(7453/11)*c"),
    ("b = 1276 ∧ r = 0", "b = 1277 ∧ r = 0"),
    ("4*c)*F*F", "4*c)*E*F"),
    ("minpoly ℚ (dim N)", "minpoly ℚ (dim (N+1))"),
    ("36/((N:ℚ)-6)\n    ∃ (n", "36/((N:ℚ)-7)\n    ∃ (n"),
    ("1 ≤ n ∧ branches", "1 < n ∧ branches"),
    ("(414/95:ℝ)^n ≤ N", "(414/95:ℝ)^n < N"),
    ("≤ 500000*(414/95:ℝ)^n", "≤ 499999*(414/95:ℝ)^n"),
    ("natDegree = 2*n ∧", "natDegree ≤ 2*n ∧"),
    ("aeval (variableZ (dim N)) (equation a b r c n)", "aeval (variableZ (dim (N+1))) (equation a b r c n)"),
    ("exponent N ≤ 2*n", "exponent N < 2*n"),
    ("0 < gamma ∧ ∀ N : ℕ, 66822 ≤ N", "0 ≤ gamma ∧ ∀ N : ℕ, 66822 ≤ N"),
    ("gamma/22020 * Real.log N", "gamma/22019 * Real.log N"),
    ("Real.log N ≤ exponent N ∧", "Real.log N < exponent N ∧"),
    ("2/Real.log (414/95) * Real.log N", "2/Real.log (414/94) * Real.log N"),
    ("N = 6+8*(2*i+1)", "N = 6+8*(2*i+2)"),
    ("N = 6+8*(2*i+1)) ∧\n  2*(414/95:ℝ)^m < qOf N", "N = 6+8*(2*i+1)) ∧\n  2*(414/95:ℝ)^m ≤ qOf N"),
    ("qOf N ≤ 3*(414/95:ℝ)^m\n\n/-- The upper limit", "qOf N < 3*(414/95:ℝ)^m\n\n/-- The upper limit"),
    ("atTop, ∃ N : ℕ, band N", "atTop, ∀ N : ℕ, band N"),
    ("2*(2*2^k-1) ≤ exponent N", "2*(2*2^k-1) < exponent N"),
    ("exponent N ≤ 2*(2*2^k)", "exponent N < 2*(2*2^k)"),
    ("limsup (fun N : ℕ => (exponent N:ℝ)", "liminf (fun N : ℕ => (exponent N:ℝ)"),
    ("atTop = 2/Real.log (414/95)", "atTop = 2/Real.log (415/95)"),
    ("fibre N = second.E (36/(N-6))", "fibre N = second.E (35/(N-6))"),
    ("exponent N = Module.finrank ℚ ℚ⟮dim N⟯", "exponent N = Module.finrank ℚ ℚ⟮dim (N+1)⟯"),
    ("Interpretation ∧ AllReal ∧ Increasing", "Interpretation ∧ AllReal ∧ AllReal ∧ Increasing"),
    ("(j-g,(z-15)*g+(z+1)*j)", "(j+g,(z-15)*g+(z+1)*j)"),
    ("(15-z)*g^2-2*(z-3)*g*j", "(15-z)*g^2+2*(z-3)*g*j"),
    ("4*11*j*(j-g)", "4*11*j*(j+g)"),
    ("r*((15-z)*r-4*11*j)", "r*((15-z)*r+4*11*j)"),
    ("4*16^m*7452", "4*16^m*7451"),
    ("144*j*(j-g)", "145*j*(j-g)"),
    ("36*11*coeff₁", "35*11*coeff₁"),
    ("(grow 1 8 z m).2", "(grow 1 8 z m).1"),
    ("(grow 587 1276 z m).1", "(grow 587 1275 z m).1"),
    ("(MvPolynomial.X 0) (MvPolynomial.X 1)", "(MvPolynomial.X 1) (MvPolynomial.X 0)"),
    ("2 ≤ n → 0 < deg (family b n)", "2 < n → 0 < deg (family b n)"),
    ("Irreducible (generic (family b n))", "Irreducible (generic (family (!b) n))"),
    ("(p.coeff i).natAbs", "(p.coeff i).natAbs + 1"),
    ("(family i m).totalDegree ≤ 2*m+2", "(family i m).totalDegree ≤ 2*m+1"),
    ("1 ≤ maxCoeff (family i m)", "0 ≤ maxCoeff (family i m)"),
    ("2^(64*(m+1))", "2^(64*m)"),
    ("∃ C : ℝ, 0 < C ∧ ∀ p : Plane", "∃ C : ℝ, 0 ≤ C ∧ ∀ p : Plane"),
    ("boundedGRH p.totalDegree →", "boundedGRH (p.totalDegree+1) →"),
    ("1 ≤ T → ((failures p T).card", "1 < T → ((failures p T).card"),
    ("Real.sqrt T * (p.totalDegree:ℝ)^2", "T * (p.totalDegree:ℝ)^2"),
    ("Real.log (2*(maxCoeff p:ℝ))", "Real.log (3*(maxCoeff p:ℝ))"),
    ("Module.finrank ℚ K ≤ d", "Module.finrank ℚ K < d"),
    ("s.re = 1/2", "s.re = 1/3"),
    ("0 < s.re → s.re < 1", "0 ≤ s.re → s.re < 1"),
    ("1 < s.re → Z s =", "1 ≤ s.re → Z s ="),
    ("continuation K Z → ∀ s : ℂ", "continuation K Z → ∃ s : ℂ"),
    ("(specialize p t).natDegree = deg p", "(specialize p t).natDegree ≤ deg p"),
    ("(Int.castRingHom ℚ) (t:ℚ)", "(Int.castRingHom ℚ) ((t:ℚ)+1)"),
    ("(Finset.Icc 1 T).filter fun n => ¬good", "(Finset.Ico 1 T).filter fun n => ¬good"),
    ("1 ≤ m ∧ branches a b r c m", "1 < m ∧ branches a b r c m"),
    ("exponent N ≠ 2*m", "exponent N ≠ 2*m+1"),
    ("(Finset.Icc 1 Y).filter drops", "(Finset.Ico 1 Y).filter drops"),
    ("2 ≤ Y →\n    ((exceptions Y).card", "1 ≤ Y →\n    ((exceptions Y).card"),
    ("Real.sqrt Y*(Real.log Y)^4", "Real.sqrt Y*(Real.log Y)^3"),
    ("((exceptions Y).card:ℝ)/Y", "((exceptions Y).card:ℝ)/(Y+1)"),
    ("𝓟 {N : ℕ | ¬drops N}", "𝓟 {N : ℕ | drops N}"),
    ("(𝓝 (2/Real.log (414/95)))", "(𝓝 (3/Real.log (414/95)))"),
    ("Hilbert → (∀ d : ℕ, boundedGRH d)", "Hilbert → (∃ d : ℕ, boundedGRH d)"),
    ("1 ≤ k ∧ k % 12 ≠ 4", "0 ≤ k ∧ k % 12 ≠ 4"),
    ("k % 12 ≠ 7", "k % 12 ≠ 8"),
    ("k % 12 ≠ 10", "k % 12 ≠ 11"),
    ("N % 80 = 14", "N % 80 = 15"),
    ("N % 880 = 334", "N % 880 = 335"),
    ("N % 880 = 334 ∧ 2*(414/95:ℝ)^m < qOf N", "N % 880 = 334 ∧ 2*(414/95:ℝ)^m ≤ qOf N"),
    ("qOf N ≤ 3*(414/95:ℝ)^m\n\n@[expose] def EveryBand", "qOf N < 3*(414/95:ℝ)^m\n\n@[expose] def EveryBand"),
    ("admissible k → selected N (2^k)", "admissible k → selected N (2^(k+1))"),
    ("1 ≤ k → progression N (2^k)", "0 ≤ k → progression N (2^k)"),
    ("progression N (2^k) → exponent N = 2*2^k", "progression N (2^k) → exponent N ≤ 2*2^k"),
    ("(i:ℝ) ≤ 100*(414/95:ℝ)^m", "(i:ℝ) ≤ 101*(414/95:ℝ)^m"),
    ("(i:ℝ) ≤ 8*(414/95:ℝ)^m", "(i:ℝ) ≤ 9*(414/95:ℝ)^m"),
    ("334+880*(⌈19*(414/95:ℝ)^m⌉₊", "334+880*(⌊19*(414/95:ℝ)^m⌋₊"),
    ("66822 ≤ N ∧ 1 ≤ m ∧ (N:ℝ)", "66822 < N ∧ 1 ≤ m ∧ (N:ℝ)"),
    ("1 ≤ m ∧ (N:ℝ) ≤ 500000*", "1 ≤ m ∧ (N:ℝ) ≤ 500001*"),
    ("x+y = z → x*y = 14-2*z", "x+y = z → x*y = 14+2*z"),
    ("logHeight₁ z ≤ C*Module.finrank ℚ K", "logHeight₁ z ≤ C*(Module.finrank ℚ K+1)"),
    ("(minpoly ℚ z).natDegree ≤ 2 ∧", "(minpoly ℚ z).natDegree ≤ 3 ∧"),
    ("∃ B : ℕ, ∀ m : ℕ, ∃ E : Finset ℕ", "∀ B : ℕ, ∀ m : ℕ, ∃ E : Finset ℕ"),
    ("N ∉ E →\n      let c : ℚ", "N ∈ E →\n      let c : ℚ"),
    ("2 < (minpoly ℚ z).natDegree", "2 ≤ (minpoly ℚ z).natDegree"),
    ("N % 4 = 2 ∧ N % 32 ≠ 6", "N % 4 = 1 ∧ N % 32 ≠ 6"),
    ("N % 32 ≠ 6", "N % 32 = 6"),
    ("1 ≤ k → 66822 ≤ N → seven N →", "1 ≤ k → 66821 ≤ N → seven N →"),
    ("f ∣ equation a b r c m ∧ 2*m-2 ≤ f.natDegree", "f ∣ equation a b r c m ∧ 2*m-1 ≤ f.natDegree"),
    ("∃ f : ℚ[X], Irreducible f ∧ f ∣ equation", "∃ f : ℚ[X], ¬ Irreducible f ∧ f ∣ equation"),
    ("∃ B : ℕ, ∀ k : ℕ, 1 ≤ k →", "∀ B : ℕ, ∀ k : ℕ, 1 ≤ k →"),
    ("rangeOf N m → seven N → N ∉ E →", "rangeOf N m → seven N → N ∈ E →"),
    ("Irreducible (equation a b r c m) ∧\n            (aeval", "¬ Irreducible (equation a b r c m) ∧\n            (aeval"),
    ("(equation a b r c m) = 0 → exponent N = 2*m)", "(equation a b r c m) = 0 → exponent N = 2*m-2)"),
    ("window (N m : ℕ) : Prop :=\n  2*(414/95:ℝ)^m", "window (N m : ℕ) : Prop :=\n  1*(414/95:ℝ)^m"),
    ("(∀ N ∈ Finset.Ico l (l+s), window N (2^k))", "(∃ N ∈ Finset.Ico l (l+s), window N (2^k))"),
    ("∃ D : Finset ℕ, D ⊆ Finset.Ico l (l+s)", "∃ D : Finset ℕ, D ⊆ Finset.Ico l (l+s+1)"),
    ("seven N ∧ exponent N = 2*2^k", "seven N ∧ exponent N = 2*2^k-2"),
    ("7*(s/32) ≤ D.card+B", "8*(s/32) ≤ D.card+B"),
    ("qOf N = a*second.Q (dim N) 1 n", "qOf N ≤ a*second.Q (dim N) 1 n"),
    ("edge n a N ↔ N = endpoint n a", "edge n a N → N = endpoint n a"),
    ("finish n < start (n+1) ∧", "finish n ≤ start (n+1) ∧"),
    ("∀ N ∈ Icc (start n) (finish n)", "∀ N ∈ Ioo (start n) (finish n)"),
    ("∃ θ ∈ Ioo (0:ℝ) 1,\n      Drive second", "∃ θ ∈ Ioc (0:ℝ) 1,\n      Drive second"),
    ("peak : ℝ := 4415/689", "peak : ℝ := 4414/689"),
    ("alpha : ℝ := 7/4*(second.u-3)-1", "alpha : ℝ := 7/4*(second.u-3)-2"),
    ("kappa : ℝ := second.D^2*z₀", "kappa : ℝ := second.D*z₀"),
    ("correction : ℝ := z₀*(((1-L₀)", "correction : ℝ := z₀*(((1+L₀)"),
    ("offset : ℝ := 6+36*", "offset : ℝ := 6+35*"),
    ("8352*second.ell*((correction-L₀*beta)", "8352*second.ell*((correction+L₀*beta)"),
    ("scale (n : ℕ) := (second.ell/rho)^n", "scale (n : ℕ) := (second.ell/rho)^(n+1)"),
    ("8352*a*profile n) atTop", "8353*a*profile n) atTop"),
    ("23402282949/9391107671", "23402282950/9391107671"),
    ("width n-prediction n) atTop (𝓝 0)", "width n-prediction n) atTop (𝓝 1)"),
    ("Tendsto width atTop atTop", "Tendsto width atTop atBot"),
    ("Finset.Ico (⌊finish n⌋₊+1)", "Finset.Icc (⌊finish n⌋₊+1)"),
    ("|((inside n).card:ℝ)-width n| ≤ 1", "|((inside n).card:ℝ)-width n| < 1"),
    ("|((inside n).card:ℝ)-prediction n| ≤ 1+ε", "|((inside n).card:ℝ)-prediction n| ≤ ε"),
    ("∃ n : ℕ, 2 ≤ n ∧ N ∈ inside n", "∃ n : ℕ, 3 ≤ n ∧ N ∈ inside n"),
    ("order (Y : ℝ) := Y^(1-gamma)*Real.log Y", "order (Y : ℝ) := Y^(1-gamma)"),
    ("0 < C ∧ ∀ᶠ Y : ℕ in atTop,\n    c*order Y", "0 < C ∧ ∀ᶠ Y : ℕ in atTop,\n    C*order Y"),
    ("((transitions Y).card:ℝ)/Y) atTop (𝓝 0)", "((transitions Y).card:ℝ)/Y) atTop (𝓝 1)"),
    ("normalizedGap (N : ℝ) := (second.D-dim N)*N^gamma", "normalizedGap (N : ℝ) := (second.D-dim N)*N^(gamma/2)"),
    ("lowLimit : ℝ := kappa*(8352*L₀)^gamma", "lowLimit : ℝ := kappa*(8353*L₀)^gamma"),
    ("∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto", "∃ s : ℕ → ℕ, Monotone s ∧ Tendsto"),
    ("∀ᶠ x : ℝ in atTop,\n      lowLimit-ε", "∀ᶠ x : ℝ in atTop,\n      lowLimit+ε"),
    ("normalizedGap x < rho*lowLimit+ε", "normalizedGap x < rho*lowLimit-ε"),
    ("limits = Icc lowLimit (rho*lowLimit)", "limits = Ioo lowLimit (rho*lowLimit)"),
    ("limits = Icc lowLimit (rho*lowLimit)", "limits ⊆ Icc lowLimit (rho*lowLimit)"),
    ("∃ d : ℚ, 0 < d ∧ dimH (one W x a)", "∃ d : ℚ, 0 ≤ d ∧ dimH (one W x a)"),
]


EXAMPLE_QUESTIONS = (
    "SumsetQuestion", "SumsetCriterion", "ProductQuestion", "ProductRateQuestion",
    "ProductFibreQuestion", "SpectrumQuestion", "SpectrumPlan", "SpectrumVariational",
    "SpectrumFormula", "SpectrumListQuestion", "SpectrumTestQuestion", "SpectrumPassQuestion",
    "SpectrumQuadraticQuestion", "SpectrumPartnersQuestion", "SpectrumDriveQuestion",
    "SpectrumTailQuestion", "SpectrumShapeQuestion", "SpectrumEliminateQuestion",
    "ExamplesRationalQuestion", "ExamplesTableQuestion", "ExamplesFigureQuestion",
    "ExamplesFirstQuestion",
)
EXAMPLE_TARGET = "Sumsets.Spectra.IntegerFamily.Intervals.example_results"
EXAMPLE_TYPE = ("IntegerFamily.Intervals.Sound ∧ IntegerFamily.Intervals.FirstFive ∧ "
                "IntegerFamily.Intervals.FigureOne ∧ IntegerFamily.Intervals.FirstDegrees")
EXAMPLE_CONTROLS = [
    ("N ≤ 226778 → exponent N", "N < 226778 → exponent N"),
    ("if N = 152772 then 1 else 2", "if N = 152771 then 1 else 2"),
    ("if N = 152772 then 1 else 2", "if N = 152772 then 2 else 1"),
    ("IsGreatest (partners z t) w", "IsLeast (partners z t) w"),
    (":= ends 6 4 5 6 68 2905 N", ":= ends 6 4 5 6 69 2905 N"),
    ("dimH (fibre N)).toReal", "dimH (fibre (N+1))).toReal"),
    ("(587/638,1)", "(587/638,2)"),
    ("let L := 4*(w-3)", "let L := 4*(w-2)"),
    ("t-5-36/(N-6)", "t-5-36/(N-7)"),
    ("0 < testSign N l θ n", "0 ≤ testSign N l θ n"),
    ("testSign N u φ n < 0", "testSign N u φ n ≤ 0"),
    ("(traceAt l θ n).2 ≤ (N-6)/8352", "(traceAt l θ n).2 ≥ (N-6)/8352"),
    ("if φ = 1 then 414/95", "if φ = 1 then 414/96"),
    ("min 1 (((N-6)/8352-a)/(b-a))", "min 1 (((N-6)/8352-a)/(b-a+1))"),
    ("(l:ℝ) < dim N ∧ dim N < (u:ℝ)", "(l:ℝ) ≤ dim N ∧ dim N < (u:ℝ)"),
    ("row 1 66822 197044 226778", "row 1 66822 197043 226778"),
    ("row 5 21412542 93313039 93879802", "row 5 21412542 93313039 93879803"),
    ("M ≤ N → N ≤ R", "M ≤ N → N < R"),
    ("θ (n+1)) ∧", "θ n) ∧"),
    ("equationAt N n 587 1276 0", "equationAt N n 587 1275 0"),
    ("equationAt N n 1 8 (shift", "equationAt N n 1 9 (shift"),
    ("P = 0 ∧ 0 < exponent N ∧ exponent N ≤ 2*n", "P = 0 ∧ 0 < exponent N ∧ exponent N < 2*n"),
    ("(66822,2017033333)", "(66822,2017033334)"),
    ("(1300000,2108405620)", "(1300000,2108405619)"),
    ("samples.length = 61", "samples.length = 60"),
    ("(m:ℝ)/10^10 < dim N", "(m:ℝ)/10^10 ≤ dim N"),
    ("dim N < ((m:ℝ)+1)/10^10", "dim N < ((m:ℝ)+1)/10^9"),
]


SWEEP_QUESTIONS = tuple(q for q in EXAMPLE_QUESTIONS if not q.startswith("Examples")) + (
    "SweepQuestion",)
SWEEP_TARGET = "Sumsets.Spectra.IntegerFamily.Certificates.degree_table"
SWEEP_TYPE = "IntegerFamily.Certificates.FieldDegrees ∧ IntegerFamily.Certificates.OnlyRational"
SWEEP_CONTROLS = [
    ("IsGreatest (partners z t) w", "IsLeast (partners z t) w"),
    (":= ends 6 4 5 6 68 2905 N", ":= ends 6 4 5 6 68 2904 N"),
    ("dimH (fibre N)).toReal", "dimH (fibre (N+1))).toReal"),
    ("(minpoly ℚ (dim N)).natDegree", "(minpoly ℚ (dim N)).natDegree + 1"),
    ("66822 ≤ N → N ≤ 93879802 →\n    exponent", "66821 ≤ N → N ≤ 93879802 →\n    exponent"),
    ("N ≤ 93879802 →\n    exponent", "N < 93879802 →\n    exponent"),
    ("if N = 152772 then 1", "if N = 152773 then 1"),
    ("if N ≤ 226778 then 2", "if N ≤ 226779 then 2"),
    ("if N ≤ 1069105 then 4", "if N ≤ 1069104 then 4"),
    ("if N ≤ 4837053 then 6", "if N ≤ 4837054 then 6"),
    ("if N ≤ 21412541 then 8", "if N ≤ 21412540 then 8"),
    ("then 8\n      else 10", "then 8\n      else 9"),
    ("N ≤ 93879802 →\n    ((∃ q", "N ≤ 93879803 →\n    ((∃ q"),
    ("(q:ℝ) = dim N) ↔ N = 152772", "(q:ℝ) = dim N) ↔ N = 152771"),
    ("(q:ℝ) = dim N) ↔ N = 152772", "(q:ℝ) < dim N) ↔ N = 152772"),
]

def compare(work, solution, control, *, examples=False, sweep=False):
    if sweep:
        questions, target, statement = SWEEP_QUESTIONS, SWEEP_TARGET, SWEEP_TYPE
    elif examples:
        questions, target, statement = EXAMPLE_QUESTIONS, EXAMPLE_TARGET, EXAMPLE_TYPE
    else:
        questions, target, statement = QUESTIONS, TARGET, TYPE
    for name in ("lean-toolchain", "lake-manifest.json", *(q + ".lean" for q in questions)):
        copyfile(HERE / name, work / name)
    packages = (HERE / ".lake/packages").resolve(strict=True)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(packages, target_is_directory=True)
    header = (HERE / "lakefile.toml").read_text().split("[[lean_lib]]")[0]
    header = header.replace('["SpectrumSummary"]', '["Statement"]')
    (work / "lakefile.toml").write_text(
        header + '[[lean_lib]]\nname = "Statement"\n'
        'roots = ' + json.dumps([*questions, "Statement"]) + "\n"
    )
    if control:
        # The finite criterion constructs Data with an explicit proof of the
        # cap. Vary that binder together with the field so the control still
        # elaborates. A failed build is never a successful comparison.
        if control[0].startswith("cap : ∀ i ∈ I"):
            finite = work / "SpectrumFiniteQuestion.lean"
            source = finite.read_text()
            before, after = (s.replace("cap :", "hc :", 1) for s in control)
            if source.count(before) != 1:
                raise RuntimeError("Missing cap premise of the finite criterion")
            finite.write_text(source.replace(before, after))
        files = [work / (q + ".lean") for q in questions]
        if sum(q.read_text().count(control[0]) for q in files) != 1:
            raise RuntimeError("Cannot identify the unique control substitution")
        for q in files:
            text = q.read_text()
            if control[0] in text:
                q.write_text(text.replace(*control))

    # The named axiom is a question for the comparator, never a proof premise.
    imports = (
        "import SweepQuestion\n" if sweep else
        "import ExamplesRationalQuestion\nimport ExamplesTableQuestion\nimport ExamplesFigureQuestion\n"
        "import ExamplesFirstQuestion\n"
        if examples else
        "import SpectrumDecision\nimport SpectrumSemiQuestion\nimport SpectrumAlgebraicQuestion\nimport SpectrumPartnersQuestion\nimport SpectrumPencilQuestion\nimport SpectrumAllQuestion\nimport SpectrumFiniteQuestion\n"
        "import SpectrumExceptionQuestion\nimport SpectrumPlaneBoundsQuestion\nimport SpectrumEveryBandQuestion\nimport SpectrumHeightsQuestion\nimport SpectrumSevenQuestion\n"
        "import SpectrumDistributionWindowsQuestion\nimport SpectrumOscillationQuestion\n"
    )
    (work / "Statement.lean").write_text(
        imports +
        "open Set Sumsets Sumsets.Spectra\nopen scoped Pointwise ENNReal MeasureTheory\n"
        f"axiom {target} : {statement}\n"
    )
    run(["lake", "--wfail", "build", "+Statement"], cwd=work, check=True)
    challenge = work / "statement.ndjson"
    with challenge.open("wb") as out:
        run(["lake", "env", "leanexport", "Statement", "--", target],
            cwd=work, stdout=out, check=True)
    for tool in ("con-ron", "con-leche"):
        cmd = ["lake", "env", tool, "--verified", "--jobs=5", "--compare", challenge, solution]
        result = run(cmd, cwd=work, capture_output=True, text=True)
        report = result.stdout + result.stderr
        if control and control != IRRELEVANT:
            if result.returncode == 0 or f"axiom {target} is not justified" not in report:
                raise RuntimeError(f"Expected rejection of the modified question\n{report}")
            print(tool, "rejected the substitution", " → ".join(control), flush=True)
        else:
            if result.returncode != 0 or f"axiom {target} justified by the solution" not in report:
                raise RuntimeError(f"Failed to justify the question\n{report}")
            case = "with unused triple product statement altered" if control else "as written"
            print(tool, "justified", target, case, flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    if not (HERE / "SumsetQuestion.lean").is_file():
        cli.error("First assemble the proof with assemble.py. See README.md.")
    cli.add_argument("solution", type=Path, help="File written by verify.py --export")
    target = cli.add_mutually_exclusive_group()
    target.add_argument("--examples", action="store_true",
                        help="Check the separate statement for Figure 1 and the integer ranges")
    target.add_argument("--sweep", action="store_true",
                        help="Check the statement for the exact field degrees throughout §12")
    args = cli.parse_args()
    solution = args.solution.resolve(strict=True)
    changes = SWEEP_CONTROLS if args.sweep else EXAMPLE_CONTROLS if args.examples else CONTROLS
    for control in [None, IRRELEVANT, *changes]:
        with TemporaryDirectory(prefix="question-") as directory:
            compare(Path(directory), solution, control, examples=args.examples, sweep=args.sweep)
