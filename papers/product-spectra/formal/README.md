# Hausdorff dimensions for three uniform approximation exponents

Daniel Campagnoli · Lean 4.37.1 · Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`

The project includes its dependencies on the addition and product results. [SpectrumSummary.lean](SpectrumSummary.lean) proves the combined statement `Sumsets.Spectra.spectrum_results`. [SpectrumAudit.lean](SpectrumAudit.lean) lists declarations to inspect. [audit.txt](audit.txt) records their types and axiom reports.

| Result | Statement | Proof |
|---|---|---|
| Theorem 1, finite test, algebraicity and possible degrees | [Finite.TheoremOne](SpectrumFiniteQuestion.lean) | [TheoremOne](SpectrumTheoremOne.lean) |
| Theorem 2 up to and including the sharp upper limit | [Unconditional](SpectrumMainQuestion.lean) | [TheoremTwo](SpectrumTheoremTwo.lean) |
| Theorem 2, density and (26) given two explicit hypotheses | [Conditional](SpectrumDistributionQuestion.lean) | [DensityLimit](SpectrumDensityLimit.lean) |
| §3, variational formula | [Formula](SpectrumFormula.lean) | [Identity](SpectrumIdentity.lean) |
| §4, two values | [Duo](SpectrumDuo.lean) | [Solve](SpectrumSolve.lean) |
| §6, a section with infinitely many gaps | [BandQuestion](SpectrumBandQuestion.lean) | [Gaps](SpectrumGaps.lean) |
| Theorem 1, density for each degree on some interval (§8) | [AllQuestion](SpectrumAllQuestion.lean) | [AllDegrees](SpectrumAllDegrees.lean) |
| §9, the two intervals | [IntervalQuestion](SpectrumIntervalQuestion.lean) | [IntervalSplit](SpectrumIntervalSplit.lean) |
| §9, endpoint law and lengths | [WidthQuestion](SpectrumWidthQuestion.lean), [WidthCountQuestion](SpectrumWidthCountQuestion.lean) | [WidthLaw](SpectrumWidthLaw.lean), [WidthCount](SpectrumWidthCount.lean) |
| §9, integer count through a cutoff | [DistributionWindowsQuestion](SpectrumDistributionWindowsQuestion.lean) | [TransitionCount](SpectrumTransitionCount.lean) |
| §9, all limiting values of the scaled dimension gap | [OscillationQuestion](SpectrumOscillationQuestion.lean) | [Oscillation](SpectrumOscillation.lean) |
| §10, Lemma 9 and the exceptional roots | [HeightsQuestion](SpectrumHeightsQuestion.lean) | [HeightAll](SpectrumHeightAll.lean), [SmallExceptions](SpectrumSmallExceptions.lean) |
| §11, the seven residue classes | [SevenQuestion](SpectrumSevenQuestion.lean) | [SevenClasses](SpectrumSevenClasses.lean), [SevenCount](SpectrumSevenCount.lean) |
| §11, Proposition 10 | [ExactBands](SpectrumExactQuestion.lean), [EveryBand](SpectrumEveryBandQuestion.lean) | [ExactBands](SpectrumExactBands.lean), [ThreePrimes](SpectrumThreePrimes.lean) |

Read `Finite.TheoremOne` and `AllDegrees.DenseDegrees` together for Theorem 1. Both are conjuncts of `spectrum_results`. The finite test uses explicit bounds on the number of steps and real inequalities. The executable calculation below covers two arguments. The proof of the upper limit in Theorem 2 needs only the height of the selected real root and one residue class. Lemma 9 and the seven-class argument are checked separately. The density result for degree drops in §12 takes [the uniform Hilbert estimate and the zeta hypothesis](SpectrumHilbertQuestion.lean) as premises. The proof does not import an external verification of either one.

## Figure 1 and the integer ranges in §12

[ExamplesSummary](ExamplesSummary.lean) combines four unconditional results. [ExamplesRationalQuestion](ExamplesRationalQuestion.lean) defines a rational test for a rigorous interval around the geometric dimension. If `enclose n N l u` succeeds, then $l<d_N<u$. A failed test gives no conclusion.

* [FigureOne](ExamplesFigureQuestion.lean) locates all 61 plotted heights between consecutive multiples of $10^{-10}$. The lines between points only guide the eye.
* [FirstFive](ExamplesTableQuestion.lean) gives the correct branch, polynomial and degree bound for all 93,812,981 integers in the table. [Ten rational comparisons](ExamplesTable.lean) determine the boundaries.
* [FirstDegrees](ExamplesFirstQuestion.lean) proves that the degree is two on $66822\le N\le226778$ except at $152772$, where it is one. [Testing square residues](ExamplesSquares.lean) leaves just that integer. The next proof treats all four larger rows.

The [audit](examples.txt) covers 33 results. Its proof export and statement comparisons are separate from those of the main theorems.

## Proposition 11

[FieldDegrees and OnlyRational](SweepQuestion.lean) specify the field degree at each integer from 66,822 to 93,879,802. [The proof](SweepSummary.lean) shows that only $N=152772$ gives a rational dimension. The degree is $2n$ everywhere else in row $n$. This is a finite, unconditional assertion. Whether there are infinitely many exceptions is open.

* [Orbit](SweepOrbit.lean) and [Gauss](SweepGauss.lean) prove the irreducibility test. With $r=2n$, choose $p\equiv1\bmod r$ and $y^r=g$ so that Frobenius cycles the $r$ roots. A polynomial of degree below $r$ with nonzero linear coefficient takes distinct values on the cycle. One of these values is a root of the reduction.
* [Reduction](SweepReduction.lean) checks the root identity. [Wrap](SweepWrap.lean) proves that evaluating in base $2^{448}$ does not mix coefficients. [Cover](SweepCover.lean) turns the 39,147 certificates into a proof for 93,653,024 integers. [Controls](SweepControls.lean) includes mutations of the first quartic certificate.
* [Rows](SweepRows.lean) proves the eight polynomial identities after $Z=7-8X$. [Specialize](SweepSpecialize.lean) transfers irreducibility to (25) and obtains the actual field degree. The first row uses the discriminant proof above.

The [67-result audit](sweep.txt) includes the aggregate theorem `Sumsets.Spectra.IntegerFamily.Certificates.degree_table`. No Python result is a premise. Lean checks all supplied witnesses. Use `--sweep --lean-only` for the build and axiom audit, or run both `--sweep` commands below to check the export and compare the statement.

## Verification

Use Git, Elan and Python 3.11 or newer. Run the commands in this directory. The first command fetches the pinned dependencies. Use a new output file for each export.

```sh
export LEAN_NUM_THREADS=4
python3 -I -B -W error verify.py --cache
out=$(mktemp -d)
python3 -I -B -W error verify.py --export "$out/spectra.ndjson"
python3 -I -B -W error compare.py "$out/spectra.ndjson"
python3 -I -B -W error verify.py --examples --export "$out/examples.ndjson"
python3 -I -B -W error compare.py --examples "$out/examples.ndjson"
python3 -I -B -W error verify.py --sweep --export "$out/sweep.ndjson"
python3 -I -B -W error compare.py --sweep "$out/sweep.ndjson"
```

For just the clean build and the axiom audit, run `python3 -I -B -W error verify.py --lean-only` after the cache step. The full run also replays the modules and checks the proof export with Lean, con-ron, con-leche and Nanoda. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A control removes `propext` and checks that Nanoda rejects the export.

The comparison constructs a separate question without access to the proof modules. The two comparators must justify its target, accept a change outside its dependencies and reject the 280 substitutions in the main statement, 27 in the examples and 15 in Proposition 11 listed in [compare.py](compare.py). Each substitution requires a new comparison. This is the longest test.

## Two rational arguments

Run the example in §4 with ordinary exponent $1+W=5$, arguments $2,3$ and values $3/7,1/6$.

```sh
lake --wfail build +SpectrumSolve
lake env lean --run Pair.lean 4 2 3 3/7 1/6
```

The answer is `23/99`. Infeasible or unordered data give `none`. With no command-line arguments the program reads one case per line. [The proved function](SpectrumSolve.lean) acts on rationals. The text interface is tested separately.
