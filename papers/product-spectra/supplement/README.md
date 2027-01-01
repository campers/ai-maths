# Hausdorff dimension calculations and the degree count

[Paper](../product-spectra.pdf) · [Portable project](../formal/README.md) · [Verification commands](../README.md#proof-verification)

## Finite rational prescriptions

For the set in Theorem 1 the [rational test](formal/spectra/decision/RationalDecision.lean) decides nonemptiness and comparison with a rational threshold. The [interval calculation](formal/spectra/decision/RationalCalculation.lean) gives upper and lower bounds separated by any specified power $2^{-n}$. Both results hold inside every nonempty open interval. The proofs use Lean 4.37.1.

Run these commands from the paper directory, one level above this guide.

```sh
base="$PWD/supplement"
spectra="$PWD/formal"
experiments="$PWD/experiments"
d="$base/formal/spectra/decision"
(cd "$spectra" && python3 -I -B -W error verify.py --cache)
python3 -I -B -W error "$d/verify.py" "$spectra" --run "$d/Query.lean" --timeout 600 <<'EOF'
test 7/25 4 1=1/2 2=1/4
bounds 10 4 1=3/8 2=1/4 3=1/8
EOF
```

The first dimension is at least $7/25$, with equality in this example. The second is in $[321/1024,161/512]$. See the [calculator guide](formal/spectra/decision/README.md) for the exact input conventions, 24 tests of the interpreter and a comparison with the independent rational calculation.

## The integer family

[Proposition 8](formal/spectra/transition/BackwardQuestion.lean) identifies the transition by running the recurrence backwards. The [degree count](formal/product-inputs/joint/ProductStatement.lean) uses the largest index satisfying (19). The [portable argument](formal/product-inputs/joint/ProductApplication.lean) takes two inputs, the uniform specialization bound and the zero condition for Dedekind zeta functions. Both are explicit in [the theorem types](../formal/SpectrumHilbertQuestion.lean).

In the [joint project](formal/product-inputs/joint/README.md), Lean 4.37.0-rc2 checks [the theorem with both input proofs supplied](formal/product-inputs/joint/ProductBoth.lean). The combined theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The guide pins the source revisions, the edits needed to compile on the same Lean release, and the commands for comparing exported statements and proofs. This directory includes the build scripts and edits. Fetch the third-party libraries separately. The paper and the portable statements remain readable without those builds.

## A second implication for the zeta condition

[HeckeInput.lean](formal/product-inputs/hecke/HeckeInput.lean) proves the zeta condition from [GLn’s Hecke critical-line statement](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean#L15). This comparison takes the latter as a hypothesis. It is independent of the proof used in the joint project. It does not verify the GLn library. See [Sutherland’s verification record](https://math.mit.edu/~drew/gln/) for the scope of the upstream challenge.

Set `base` as above. After preparing `$w/joint` according to the joint guide and building its `app` stage, run

```sh
g=$(mktemp -d)
rev=2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474
p=GaussianModel/Foundations
mkdir -p "$g/$p/Statement"
for f in Challenge.lean comparator.json "$p/RiemannHypothesisAndCodes.lean" \
  "$p/Statement/HeckeRiemannHypothesis.lean" "$p/Statement/CriticalLine.lean"
do
  curl -fLsS "https://raw.githubusercontent.com/constantterm/gln/$rev/$f" -o "$g/$f"
done
python3 -I -B -W error "$base/formal/product-inputs/hecke/verify.py" "$g" \
  --project "$w/joint" --jobs 2 --controls
```

The script checks five source digests. Only the two upstream files defining the relevant statements are compiled. Both comparators must accept the implication and reject the question formed by deleting the Hecke premise.
