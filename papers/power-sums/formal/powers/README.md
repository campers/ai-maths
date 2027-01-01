# Components and regular sequences of power sums

[Manuscript](../../power-sums.pdf) · [Lake project](lakefile.toml) · [Audit](Audit.lean) · [Verifier](../verify.py)

The project pins Lean 4.37.1 and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The declarations below are in the `PowerSum` namespace.

| Result | Declarations |
|---|---|
| [Quadric pairs](PrimePowers.lean) for $b>2$ | `quadric_prime_iff`, `quadric_normal_iff`, `answer_css` |
| [Triples in four variables](FourPowers.lean) | `regular_three`, `answer_kumar` |
| [Supplementary recovery and counts](PowerSums.lean) | `weighted_recovery`, `weighted_count`, `unweighted_recovery`, `unweighted_count` |

## Reproduction

Start in [the paper directory](../..) with a POSIX shell, Git, Python 3.11 or later and [elan](https://github.com/leanprover/elan). The first run downloads the toolchain and dependencies. The complete verifier uses the proof checkers distributed with the tested Lean toolchain on macOS arm64.

```sh
cd formal/powers
lean --version
lake exe cache get $(grep -h '^public import Mathlib' *.lean | cut -d' ' -f3 | sort -u)
cd ../..
LEAN_NUM_THREADS=4 python3 -I -B -W error formal/verify.py --powers
```

For a build alone run `lake --wfail build` here after fetching the cache. The verifier copies the sources into a temporary project and reuses only the cached dependencies. It rebuilds with warnings treated as errors, checks 60 axiom reports, replays 41 modules and exports 17 declarations with their proof dependencies.

Lean, Con-Ron, Con-Leche and Nanoda check the export. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The final test must reject the same export after withdrawing permission for `propext`.
