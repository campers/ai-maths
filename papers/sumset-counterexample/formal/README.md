# Lean proofs for sums of exact irrationality classes

[Paper](../sumset-counterexample.pdf) · [Counterexample](Counterexample.lean) · [Lower bounds](SumsetQuestion.lean) · [Classification](SumsetCriterion.lean) · [Conclusion](TripleSums.lean) · [Audit](Audit.lean) · [Recorded declarations](audit.txt)

```lean
import TripleSums
open Sumsets
#check Sumsets.complete_result
-- Sumsets.complete_result : Agreement ∧ Matching ∧ Family ∧ Spectrum ∧ Bounds ∧
--   ¬FiniteConjecture ∧ Membership ∧ Classification ∧ CommonSumset ∧ ThreeSummands
```

[SumsetQuestion.lean](SumsetQuestion.lean) imports only Mathlib. [SumsetCriterion.lean](SumsetCriterion.lean) imports only that file. These two files specify every quantifier in the statement. Addition of sets is pointwise and the complement is taken in $\mathbb R$.

| Result | Contents | Files |
|---|---|---|
| `Agreement` | At finite exponents $r\ge2$, the class `Exact r` from [Schleischitz’s equation (6), p. 6](https://doi.org/10.1007/s00025-023-02000-7) equals `W r`. Unbounded orders under either convention correspond to Mathlib’s `Liouville`. | [RationalOrders](RationalOrders.lean) |
| `Matching` | Lemma 2 transfers approximations across a difference. The constant $C$ and growth exponent $\theta$ are arbitrary in the stated ranges. | [ScaleMatching](ScaleMatching.lean) |
| `Family` | Construction in Theorem 3 using primitive pairs of integers and a unimodular basis | [Farey](Farey.lean), [Primitive](Primitive.lean), [Lattice](Lattice.lean), [Windows](Windows.lean) |
| `Window.mass` | Separation and coding give a uniform lower bound at each vertex. Subdivision gives infinite critical measure. | [Spacing](Spacing.lean), [WideTree](WideTree.lean), [WideSize](WideSize.lean) |
| `Cover.upper` | The upper bound in Theorem 3 counts distinct centres in denominator ranges. Fractions in the hypothesis need not be reduced. | [CoverCount](CoverCount.lean), [CoverCost](CoverCost.lean), [CoverSize](CoverSize.lean) |
| `Spectrum` | Theorem 3, including the lower limit on growth, the dimension formula and the critical measure. At $\theta=w-1$ every irrational in `AllScales w θ` has exponent exactly $w$. | [OrderBounds](OrderBounds.lean), [ScaleSpectrum](ScaleSpectrum.lean) |
| `Bounds` | The lower bounds in Theorem 1 allow variable input exponents in `Low r` and `High s`. The two finite cases and the infinite endpoint follow by taking limits of dimension bounds. | [Optimise](Optimise.lean) |
| `¬FiniteConjecture` | The pair $(2,7)$ suffices to refute the universal assertion in [Conjecture 2, p. 12](https://doi.org/10.1007/s00025-023-02000-7). | [Counterexample](Counterexample.lean) |
| `Membership` | Theorem 4, from (5) to exclusion of a sum. The condition uses all sufficiently large real scales. | [BlockMatching](BlockMatching.lean) |
| Converse in `Membership` | §7 selects a prime, bounds the number of excluded numerators, then constructs the two summands. | [SieveGrids](SieveGrids.lean), [SieveSmall](SieveSmall.lean), [SieveLarge](SieveLarge.lean), [SieveBudget](SieveBudget.lean), [SieveChoice](SieveChoice.lean), [SieveStep](SieveStep.lean), [SieveIteration](SieveIteration.lean), [TrackOrders](TrackOrders.lean) |
| Upper bounds | §§8–9 count rational centres, bound covering costs, bracket the exponent and maximise the resulting function. | [CountBounds](CountBounds.lean), [LinkCounts](LinkCounts.lean), [BandCost](BandCost.lean), [LinkOrders](LinkOrders.lean), [LinkMaximum](LinkMaximum.lean), [LinkDimension](LinkDimension.lean) |
| `Classification` | Theorem 1 combines the bounds, gives the cases of equality and proves zero measure at every positive critical dimension. | [StrictBound](StrictBound.lean), [ExactSums](ExactSums.lean) |
| `CommonSumset` | Corollary 5 identifies the targets admitting every exponent pair. The complement has dimension one and zero Lebesgue measure. | [TripleSums](TripleSums.lean) |
| `ThreeSummands` | Corollary 5 covers all finite and infinite cases of [Problem 4, p. 12](https://doi.org/10.1007/s00025-023-02000-7). | [TripleSums](TripleSums.lean) |

`RationalOrders` counts distinct rationals with error at most $q^{-u}$ using the reduced denominator. `Orders` asks for a positive error strictly below $b^{-u}$ at arbitrarily large natural denominators. The exact exponent is a least upper bound (`IsLUB`). No attainment assumption enters the proof.

[Counterexample.lean](Counterexample.lean) proves `order_seven` and `finite_conjecture_false` directly from the family with $w=7$ and $\theta=6$. A compact subset of $W_7$ of dimension $1/7$ is disjoint from $W_2+W_7$. [Sumsets.lean](Sumsets.lean) improves the bound to $1/6$ for the full complement. [ExactSums.lean](ExactSums.lean) proves equality in `seven_exact` and gives the second example in `thirty_exact`.

In (5) reducing $u/v$ cannot increase $v$ or $|z-u/v|(Pv)^t$. Thus `Blocks` uses a rational and its reduced denominator. This reduction would lose the lower cutoff in (2), where `Scales` instead uses integers.

In §7 the paper numbers the two steps separately. In `paired_step` Lean groups the steps for $x$ and $z-x$ into a pair indexed by $n\ge0$. It uses $\varepsilon_n=1/(n+1)$, $R_w=w+\varepsilon_n$ and $F_w=w+\varepsilon_{n+2}$. For the infinite exponent the target at pair $n$ is $r+n$. Both schedules give $w<F_w<\min(R_w(n),R_w(n+1))$ and let the finite upper bounds decrease to the prescribed exponent.

The critical measure proof uses the Hausdorff measure defined by sums of powers of diameters. The upper bound uses Mathlib’s outer measures at positive diameter cutoffs. No external numerical certificates or continued fraction theorems enter the proof. The historical comparison and alternative deduction in §11 are written arguments.

## Reproduction

From the paper directory, one level above this guide, use a POSIX shell, Git, [Elan](https://github.com/leanprover/elan) and Python 3.11 or later. The first command needs network access. Run the other commands after it finishes.

```sh
LEAN_NUM_THREADS=4 python3 -I -B -W error formal/verify.py --cache
out=$(mktemp -d)
LEAN_NUM_THREADS=4 python3 -I -B -W error formal/verify.py --export "$out/solution.ndjson"
LEAN_NUM_THREADS=4 python3 -I -B -W error formal/compare.py "$out/solution.ndjson"
```

To check only the counterexample after the dependency fetch, run the following from the paper directory. This target excludes the optimisation and all the converse arguments.

```sh
(cd formal && lake --wfail build +Counterexample && lake env leanchecker --verbose Counterexample)
```

For a shorter check of the full result, run `python3 -I -B -W error formal/verify.py --lean-only`. This builds the sources and checks the statement and axiom reports. Running [verify.py](verify.py) without an option includes the kernel replays and removes the temporary export on exit.

[Lean 4.37.1](lean-toolchain) includes the proof checkers used here. The [manifest](lake-manifest.json) pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The recorded build was on macOS arm64.

## Verification record

The script checks the Mathlib revision, copies the sources into an empty temporary project, and shares only its external dependency cache with the checkout. It treats Lean warnings as errors. All 106 audited declarations reported exactly `propext`, `Classical.choice` and `Quot.sound`. The script compares the regenerated report with [audit.txt](audit.txt), ignoring whitespace.

Lean’s `leanchecker` replayed the 37 proof and statement modules. The export contained 42,311 declarations, including dependencies, in 280,614,043 bytes. Lean’s `leanchecker --from-export`, Con-Ron and Con-Leche in `--verified` mode, and Nanoda accepted the export. Nanoda rejected it when `propext` was removed from its list of permitted axioms.

[compare.py](compare.py) builds a separate project containing the two statement files and a temporary axiom for the proposition the solution must justify. The proof never imports that axiom. Con-Ron and Con-Leche matched the solution to the original question, then each rejected all twelve modifications below with the theorem name unchanged.

- Replace the least upper bound condition in `Exact` with membership at the proposed exponent.
- Restrict the integer numerator in (2) to a natural number.
- Allow equality in the strict threshold of `Avoids`.
- Replace $2\theta-w$ by $\theta-w$ in the dimension formula `D`.
- Replace $\sqrt{2r}$ by $\sqrt r$ in the second case of `Lower`.
- Replace every sufficiently large real scale in (5) with arbitrarily large scales.
- Replace $Pv$ by $P+v$ in (5).
- Move the threshold from $r(r+1)$ to $r(r+2)$.
- Replace zero critical measure by infinite measure for the Liouville endpoint.
- Replace membership for every pair by membership for some pair.
- Assert that the intersection itself has zero Lebesgue measure.
- Replace the whole line by the empty set in the three-class conclusion.

Rejection detects a changed question. It does not decide the modified proposition.
