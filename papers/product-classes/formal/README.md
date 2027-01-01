# Products of exact irrationality classes

The statement in [ProductQuestion.lean](ProductQuestion.lean) imports only definitions from the addition question. [Products.lean](Products.lean) proves `Sumsets.product_result`. [ProductSummary.lean](ProductSummary.lean) collects this result, the [target spectrum](ProductTargetQuestion.lean), the [local Hausdorff dimensions](ProductFibreQuestion.lean), [packing dimensions](ProductPackingQuestion.lean), [one compact set for an entire range of partners](ProductSharpQuestion.lean), [simultaneous pairs](ProductProfileQuestion.lean) and the [uniform exponent criterion](ProductRateQuestion.lean) together with [two prescribed values](ProductRowsQuestion.lean) and [the three-value obstruction](ProductChordQuestion.lean) in `Sumsets.product_theorems`. The standalone proof includes the exact addition sources from version 3.

All required Lean sources are included. Run these commands in the `formal` directory.

```sh
export LEAN_NUM_THREADS=4
python3 -I -B -W error verify.py --cache
out=$(mktemp -d)
python3 -I -B -W error verify.py --export "$out/products.ndjson"
python3 -I -B -W error compare.py "$out/products.ndjson"
```

## Statements and proof dependencies

The text of [the source question](https://arxiv.org/pdf/2002.08228v5#page=11) refers to [Theorem 3.4 on page 10](https://arxiv.org/pdf/2002.08228v5#page=10). In Lean, `*` and `+` on sets of reals use the pointwise operations. `Exact r` uses distinct rationals in lowest terms. Infinite order is Mathlib's `Liouville` predicate. `AtLeast r A` says that the whole set `A` is one prescribed class of order at least `r`. It does not allow an arbitrary subset of that class.

| Claim | Declaration in `Sumsets.MulGrid` | Proof |
|---|---|---|
| Reciprocal and exclusion | `inv_order`, `blocks_mixed` | [ProductNecessity](ProductNecessity.lean) |
| Slope count | `det_bound`, `slope_count` | [ProductPairs](ProductPairs.lean), [ProductDivisors](ProductDivisors.lean) |
| Selection at a common scale | `select` | [ProductChoice](ProductChoice.lean) |
| Two disjoint children per pair | `paired`, `branch` | [ProductIteration](ProductIteration.lean) |
| Membership and continuum many local choices | `product_criterion`, `local_products` | [ProductExact](ProductExact.lean) |
| Uniform inclusion, critical nullity and limit as the minimum grows | `problem_five` | [ProductProblem](ProductProblem.lean) |
| Finite-pair intersection and strict bound | `finite_from`, `strict_bound` | [ProductProblem](ProductProblem.lean) |
| Direct sharp limit with one compact set of omitted targets | `compact_tail`, `direct_limit_finite`, `direct_sharp_family` | [ProductSharp](ProductSharp.lean) |
| Equality off zero, dimensions, sharp limit at fixed smaller exponent | `product_agreement`, `product_classification`, `sharp_family` | [ProductAgreement](ProductAgreement.lean) |
| Three-factor covering | `three_factors` | [Products](Products.lean) |
| Exact order on the compact window family | `window_excess`, `exact_window` | [ProductWindow](ProductWindow.lean) |
| Missing targets on one level | `level_finite`, `level_infinite`, `target_spectrum` | [ProductThreshold](ProductThreshold.lean), [ProductLevels](ProductLevels.lean) |
| Liouville targets | `factorial_blocks`, `infinite_targets` | [ProductFast](ProductFast.lean), [ProductResidual](ProductResidual.lean) |
| Separated fractions and closed null sets | `rich`, `few_hits`, `keep` | [ProductDensity](ProductDensity.lean), [ProductAvoid](ProductAvoid.lean) |
| Coding in an interval and inverse bounds | `encode`, `local_code`, `factor_mass` | [ProductCode](ProductCode.lean), [ProductMass](ProductMass.lean) |
| Both factor sets in every interval | `factor_spectrum` | [ProductSize](ProductSize.lean) |
| Disjoint interval estimates and the local packing dimensions | `packing_spectrum` | [Lower bound](ProductPackingLower.lean), [upper bound](ProductPackingUpper.lean), [both factors](ProductPacking.lean) |
| Critical window mass and all partners at once | `window_large`, `complete_profiles` | [ProductWindowMass](ProductWindowMass.lean), [ProductProfiles](ProductProfiles.lean) |
| Uniform criterion and necessary bounds | `uniform_criterion`, `uniform_bounds` | [ProductUniform](ProductUniform.lean), [ProductAlignment](ProductAlignment.lean) |
| Prescribed uniform exponents at fixed ordinary order | `realise_lines`, `two_rows`, `seven_cutoffs` | [ProductLines](ProductLines.lean), [ProductRows](ProductRows.lean) |
| Failure of pairwise sufficiency | `chord_restriction`, `pair_only` | [ProductOrdered](ProductOrdered.lean), [ProductChord](ProductChord.lean) |
| Worked examples | `first_cutoff`, `second_cutoff`, `seven_level`, `peak_level` | [ProductTargets](ProductTargets.lean) |

`ProductProblem` can be built without `ExactSums` or `TripleSums`. It uses the earlier estimates for rational approximations in `BlockMatching` and `StrictBound`. The exact comparison with addition and the lower dimension bounds in `ProductAgreement` use the checked addition results.

For a product that occurs, `FactorSpectrum` gives local Hausdorff dimension $2/s$ for either factor when $s$ is the higher order. The dimension is zero at infinite order. Below dimension one, removing countably many closed null sets leaves a set of non-σ-finite critical measure. `ThickCover` says every countable cover contains a member whose closure has positive length. [PackingSpectrum](ProductPackingQuestion.lean) gives packing dimension one in every open interval for each factor, including two infinite orders.

The definitions follow [Edgar, §1A (1.1)–(1.2)](https://people.math.osu.edu/edgar.2/preprints/gauge_variation/gauge.pdf#page=2). Use disjoint open intervals of positive diameter at most $\delta$, with centres in the set. First take the supremum of the sums of their $d$th powers, then the infimum over $\delta>0$. For packing measure take the infimum of sums of these premeasures over countable covers. For $d<1$ every cover has a member of infinite premeasure. For $d>1$ every bounded set has zero premeasure. [The critical exponent](ProductPacking.lean) therefore equals one.

At ordinary order 7, `SevenCutoffs` says that the last partner at order 3 ranges over the closed interval [273/16, 18] when the last partner at order 2 is 7. `PairOnly` gives three values with each pair attainable separately and no common realisation. The finite test and joint Hausdorff dimensions for longer lists belong to a separate paper.

## Two proofs of sharpness

For $2\le r<\infty$ and $0<d<2/r$, [CompactTail](ProductSharpQuestion.lean) places the choice of a compact set **before** the last universal quantifier. There are $S>r$ and a compact set $F$ of irrationals of dimension greater than $d$ such that $F$ misses $W_r W_s$ for every finite $s>S$. The [direct argument](ProductSharp.lean) uses the rational approximations on the compact sets from [WideTree](WideTree.lean) with dimension computed in [ScaleSpectrum](ScaleSpectrum.lean). The [second proof](ProductAgreement.lean) uses the dimension for an infinite partner and a countable union.

To check the direct proof separately, run the following after fetching the cache.

```sh
python3 -I -B -W error verify.py --direct
```

This run copies 51 proof modules into a clean project. It omits `ExactSums.lean`, `TripleSums.lean`, `ProductAgreement.lean` and all subsequent classification results. It builds and exports `problem_five` and the four theorems in `ProductSharp.lean`. Shared counting and dimension arguments from the addition project are still available.

## Reproduction details

The 37 addition modules are included here and match the companion paper. Use `verify.py --lean-only` for just the warning-free build and statement/axiom audit.

The full run works in a new temporary directory. It imports only the external packages from the cache, checks the Mathlib revision, compares [the audit](ProductAudit.lean) against [the saved output](audit.txt), replays the modules with Lean, and submits one export to the Lean kernel, `con-ron --verified`, `con-leche --verified` and Nanoda. It requires rejection with `propext` withheld. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

`compare.py` builds an independent statement from eleven definition files and a temporary named challenge axiom. No solution source enters that directory. Both comparison tools must accept the original statement, accept one change outside its dependencies, and reject 73 substitutions within them. The challenge axiom is never imported into the proof. These controls test statement identity. An altered statement need not be mathematically false for its rejection to be correct.
