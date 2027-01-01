# Lean proof of the comparison and the two prime sums

[Theorems 1 and 2](../maximal-orders.pdf) · [Group definitions](OrderQuestions.lean) · [Statement](ComparisonQuestion.lean) · [Proof](NicolasProof.lean) · [Audit](Audit.lean) · [Recorded statements and axioms](audit.txt)

```lean
theorem Nicolas.answer_comparison : Nicolas.Attained ∧ Nicolas.Ratio ∧ Nicolas.Sums
```

The statement files import Mathlib and the common group definitions. The order of a matrix is its order as an element of $\mathrm{GL}_n(\mathbb Z)$. Only elements of finite order enter the supremum. The proof shows that both groups attain their suprema for every positive dimension.

- `Ratio` gives the limit of $\log(G(n)/g(n))/\log\log n$ and the power formula, with the exponent error eventually at most $3000/\log\log\log n$.
- `Sums` gives two functions of a real cutoff and a prime. The comparison holds at equality for every integer exponent in the cutoff tests once $\log x\ge100$. Both sums are asymptotic to $(x/\log x)\log\log x$, with eventual relative errors at most $1300/\log\log\log x$.
- [ComparisonProof](ComparisonProof.lean) deduces the three conclusions from a bound on Chebyshev’s $\psi$. [NicolasProof](NicolasProof.lean) supplies that bound from [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/a02847bdf0813dc023556012e50e2688e974750e/TauCeti/NumberTheory/Chebyshev/DeLaValleePoussin.lean#L106-L127). The final theorem has no arithmetic premise.

## Reproduction

Use a POSIX shell with Git, Python 3.11 or later and [Elan](https://github.com/leanprover/elan). Run from the paper directory, one level above this guide. The verifier uses only the Python standard library. The first run needs network access for the toolchain and dependencies.

[Lean 4.37.1](lean-toolchain) and [Mathlib](lake-manifest.json) at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` were used on macOS arm64. Use the versions in the manifest. The command `lake update` would change the dependency selection.

Download the pinned archive with `curl`. [tau_sources.py](tau_sources.py) verifies the names and SHA-256 digests of the 1,456 files in the required import closure. It stages those source files using this project’s Lake configuration. The archive is about 210 MiB. Allow several GiB of temporary disk space in addition to the Mathlib cache.

```sh
work=$(mktemp -d)
rev=a02847bdf0813dc023556012e50e2688e974750e
curl -fLsS "https://codeload.github.com/TauCetiProject/TauCeti/tar.gz/$rev" -o "$work/tau.tgz"
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/verify.py "$work/tau.tgz" --cache
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/verify.py "$work/tau.tgz"
```

[verify.py](verify.py) builds the proof together with the external prime number theorem and checks 14 axiom reports. The 28 December build exported 76,927 declarations in 645,698,763 bytes. Lean’s `leanchecker` replays `TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin`, `ComparisonProof` and `NicolasProof` as modules. Con-Ron and Con-Leche in `--verified` mode and Nanoda check the entire export of the 14 targets. The large combined export does not undergo a separate `leanchecker --from-export` pass.

Each verification run copies the local Lean sources into an empty temporary directory and shares only the dependency directory with the checkout. The script checks the Mathlib revision and runs the build with warnings treated as errors. It checks every expected axiom list against `propext`, `Classical.choice` and `Quot.sound`. Nanoda must also reject the same export after permission for `propext` is removed.

After fetching the cache, add `--lean-only` to the verification command to stop after the source build and axiom audit. Use `--export /path/to/new.ndjson` instead to save the checked export at a new path. The default run deletes its temporary files on exit.

## Separate check of the question

To check the statement independently of the proof imports, use these two commands after fetching the cache and keeping the archive in `$work`. The first replaces the ordinary verification command and saves its export.

```sh
out=$(mktemp -d)
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/verify.py "$work/tau.tgz" --export "$out/solution.ndjson"
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/compare.py "$out/solution.ndjson"
```

[compare.py](compare.py) compiles the two statement files in a new directory with no proof files. A temporary axiom gives the comparator the proposition to justify. The solution is built first and never imports that axiom. Con-Ron and Con-Leche must both match the solution to this question.

The script then changes one definition while keeping the theorem name and type expression intact. The second prime cutoff is changed from $(x-1)/\log x$ to $x/\log x$. Both checkers must detect the mismatch. Rejection says nothing about whether the modified statement is true.

## Reading the proof

| Part | Files |
|---|---|
| Matrix and permutation orders | [IntegralOrder](IntegralOrder.lean), [PermutationOrder](PermutationOrder.lean), [Maxima](Maxima.lean) |
| Small primes and the complementary range | [LogCut](LogCut.lean), [PrimeSlices](PrimeSlices.lean), [NicolasTotal](NicolasTotal.lean) |
| The printed exponents and the two sums | [NicolasSums](NicolasSums.lean), [ComparisonProof](ComparisonProof.lean) |
| Rounding and the quotient | [IntegralOptima](IntegralOptima.lean), [OrderRatio](OrderRatio.lean) |

A plain `lake build` in `formal/` ends at the local argument with the prime number theorem as a hypothesis. Use the commands above for the closed theorem. Sections 18–20 of the paper explain the formal proof. The finer error estimate, distribution law and strong pointwise bound in Theorems 5, 6 and 8 are proved in the text.
