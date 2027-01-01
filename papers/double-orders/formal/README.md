# Lean proof of exact doubling

[Theorem 1](../double-orders.pdf) · [Groups](OrderQuestions.lean) · [Statement](DoublingQuestion.lean) · [Proof](AnswerDouble.lean) · [Audit](Audit.lean) · [Recorded statements and axioms](audit.txt)

```lean
theorem Nicolas.answer_doubling : Nicolas.Attained ∧ Nicolas.Doubling ∧ Nicolas.Intersection
```

The two statement files use only Mathlib. `Attained` proves existence of both group maxima at every positive dimension. `Doubling` uses the largest maximizing integer at a tie. It includes measurability, the length bound $T/250$ for every sufficiently large $T$ and equality at arbitrarily large prices. `Intersection` asserts that the ranges of $G$ and $2g$ on positive dimensions have infinitely many distinct integers in common.

The proof uses [group order criteria](Maxima.lean), [overlaps of three translates](ThreeShifts.lean), a [covering estimate](SwitchCover.lean) and the [construction of a common price](DoubleChoice.lean). [ChampionMaximum](ChampionMaximum.lean) and [NicolasDouble](NicolasDouble.lean) turn the price conclusion into an infinite intersection. [AnswerDouble](AnswerDouble.lean) proves the tie convention and measurability for the stated costs.

## Reproduction

Use a POSIX shell with Git, Python 3.11 or later and [Elan](https://github.com/leanprover/elan). Run from the paper directory, one level above this guide. The verifier uses only the Python standard library. The first run needs network access for the toolchain and dependencies.

[Lean 4.37.1](lean-toolchain) and [Mathlib](lake-manifest.json) at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` were used on macOS arm64. Use the versions in the manifest. The command `lake update` would change the dependency selection.

```sh
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/verify.py --cache
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/verify.py
```

[verify.py](verify.py) checks 19 axiom reports and replays four modules with `leanchecker`. It then exports the 19 targets and their dependencies. The 28 December build exported 49,680 declarations in 331,248,272 bytes. Lean’s `leanchecker --from-export`, Con-Ron and Con-Leche in `--verified` mode and Nanoda check the entire export.

Each verification run copies the local Lean sources into an empty temporary directory and shares only the dependency directory with the checkout. The script checks the Mathlib revision and runs the build with warnings treated as errors. It checks every expected axiom list against `propext`, `Classical.choice` and `Quot.sound`. Nanoda must also reject the same export after permission for `propext` is removed.

After fetching the cache, add `--lean-only` to the verification command to stop after the source build and axiom audit. Use `--export /path/to/new.ndjson` instead to save the checked export at a new path. The default run deletes its temporary files on exit.

## Separate check of the question

To check the statement independently of the proof imports, use these two commands after fetching the cache. The first replaces the ordinary verification command and saves its export.

```sh
out=$(mktemp -d)
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/verify.py --export "$out/solution.ndjson"
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/compare.py "$out/solution.ndjson"
```

[compare.py](compare.py) compiles the two statement files in a new directory with no proof files. A temporary axiom gives the comparator the proposition to justify. The solution is built first and never imports that axiom. Con-Ron and Con-Leche must both match the solution to this question.

The script then changes one definition while keeping the theorem name and type expression intact. The length bound is changed from $T/250$ to $T/249$. Both checkers must detect the mismatch. Rejection says nothing about whether the modified statement is true.

## Optional results on prime logarithms

The proof above is complete without the files in this section. For the limiting proportions in the later sections of the paper, [PrimeFrequencies](PrimeFrequencies.lean) takes `PrimeLogInput` as an explicit hypothesis, [CharacterAverage](CharacterAverage.lean) handles Fourier characters and [PrimeAverage](PrimeAverage.lean) proves the finite torus limit for continuous tests. To inspect the hypothesis and check these declarations after fetching the cache, run

```sh
(
    cd formal
    lake --wfail build +PrimeAverage
    lake env lean -DwarningAsError=true AuditAverage.lean
)
```

The arithmetic input is the [OpenAI theorem on prime logarithms](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean). [Andrew Sutherland’s records](https://math.mit.edu/~drew/schanuel/#ComplexLogarithms) provide two Lean 4.34.1 exports. [check_external.py](check_external.py) checks both SHA-256 digests, compares the challenge with the solution and replays the solution. The commands require `curl`, `zstd` and space for about 1.55 GB of decompressed exports.

```sh
work=$(mktemp -d)
for side in challenge solution
do
    file=ComplexLogarithms.$side.ndjson
    curl -fLsS "https://math.mit.edu/~drew/schanuel/exports/$file.zst" -o "$work/$file.zst" || exit 1
    zstd -dq "$work/$file.zst" || exit 1
done
LEAN_NUM_THREADS=3 python3 -I -B -W error formal/check_external.py "$work"
```

The correspondence of `algebraicIndependent_pi_primeLogs` with `PrimeLogInput` across Lean versions was checked by reading the statements. The two proofs run separately. The remaining arguments in the paper, including the passage to infinitely many primes, are written proofs.
