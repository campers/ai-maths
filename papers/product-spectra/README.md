# Hausdorff dimensions for three uniform approximation exponents

Daniel Campagnoli · Version 1 · 29 December 2026 · [Paper](product-spectra.pdf) · [Typst](source/product-spectra.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

Fix the irrationality exponent at a rational value greater than two. Prescribe finitely many values of the uniform approximation function in equation (1), with rational arguments and values. If the resulting set is nonempty, its Hausdorff dimension is algebraic. One or two prescriptions give a rational dimension. With three, varying only the last value suffices to obtain every positive algebraic degree.

In the integer family of Theorem 2 the degree grows on the scale of $\log N$. Among the 93,812,981 integers from 66,822 to 93,879,802, exactly one gives a rational dimension. At $N=152772$ the dimension is $670397/3323309$. The proof leaves open whether infinitely many integers have smaller degree than the upper bound.

The companion paper *Products of numbers with prescribed irrationality exponents* (Theorem 6) gives the product interpretation in equation (2). This directory includes all the Lean sources it uses from that paper and the earlier work on sums.

## Lean proofs

| Statement | Scope | Proof |
|---|---|---|
| Theorem 1 | Finite feasibility test, algebraicity and occurrence of every degree | [Finite test](formal/SpectrumTheoremOne.lean) · [Density for each degree](formal/SpectrumAllDegrees.lean) |
| Theorem 2 | Strict growth, limit, error, logarithmic degree and sharp limit superior | [Main result](formal/SpectrumTheoremTwo.lean) · [Limiting errors](formal/SpectrumOscillation.lean) |
| Figure 1 and Proposition 11 | All 61 plotted values and every degree in the five integer ranges | [Figure and cutoffs](formal/ExamplesSummary.lean) · [Degrees](formal/SweepSummary.lean) |
| Equation (26) and the density-one limit | The portable project assumes a uniform Hilbert irreducibility estimate and a zero condition for Dedekind zeta functions | [Premises](formal/SpectrumHilbertQuestion.lean) · [Implication](formal/SpectrumDensityLimit.lean) · [Combined proof](supplement/formal/product-inputs/joint/ProductBoth.lean) |

Only the final row uses the two analytic inputs. The [combined build](supplement/formal/product-inputs/joint/README.md) supplies both from pinned external sources on Lean 4.37.0-rc2. The [supplement](supplement/README.md) also includes Proposition 8 and an exact dimension calculator for arbitrary finite rational prescriptions.

### Proof verification

Run these commands here with Git, Elan and Python 3.11 or newer. The first step downloads the pinned dependencies. Each subsequent command builds the relevant proof from source in a fresh directory on Lean 4.37.1 and compares the statement and axiom reports with the saved transcripts.

```sh
export LEAN_NUM_THREADS=4
python3 -I -B -W error formal/verify.py --cache
python3 -I -B -W error formal/verify.py --lean-only
python3 -I -B -W error formal/verify.py --examples --lean-only
python3 -I -B -W error formal/verify.py --sweep --lean-only
```

The [verification guide](formal/README.md#verification) gives the export, kernel replay and statement comparison commands. The transcripts cover [809 main results](formal/audit.txt), [33 example results](formal/examples.txt) and [67 finite degree results](formal/sweep.txt). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Calculations

The first command regenerates the eight Lean certificate files in memory and compares their bytes. The second prints the samples for Figure 1. The last two commands compare the two-argument Lean calculator with an independent rational calculation on 11,894 inputs. They require the dependency cache from the previous step.

```sh
python3 -I -B -W error experiments/product_certificates.py --check formal
python3 -I -B -W error experiments/product_curve.py
(cd formal && lake --wfail build +SpectrumSolve)
python3 -I -B -W error experiments/spectrum_pairs.py formal
```

### Rebuilding the paper

The [build script](source/build.py) uses bundled fonts and a fixed edition time. It checks the metadata, 32 pages and 12 section bookmarks.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r source/requirements.txt
.venv/bin/python -I -B -W error source/build.py
```

Daniel Campagnoli directed the project. AI agents developed the arguments, wrote the paper and Lean proofs, and ran the checks.

The date above identifies the manuscript edition.
