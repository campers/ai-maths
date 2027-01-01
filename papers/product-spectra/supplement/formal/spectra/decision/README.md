# An exact dimension test on rational data

For rational $W>1$, a finite list $I$ of rational numbers in $[1,W)$, a prescription $a:I\to\mathbb Q$ and a rational $d\ge0$, [`answer W I a d`](RationalDecision.lean) returns a Boolean. It is true exactly if the set in Theorem 1 is nonempty and has Hausdorff dimension **at least** $d$. Setting $d=0$ decides nonemptiness. The [proof](RationalProof.lean) gives both conclusions in every nonempty open interval as well. The input list can contain repetitions. The prescribed function gives the same value at each occurrence.

The domain bounds on $W,I,d$ are hypotheses of the theorem. Invalid values of $a$ are tested by the procedure. Only values of $a$ on $I$ are evaluated. No call to an external solver or floating-point library enters `answer`.

[The interval calculation](RationalCalculation.lean) gives `none` exactly when the set is empty. Otherwise `bracket W I a n` gives two rationals enclosing the dimension, separated by $2^{-n}$. [The proof](RationalBracket.lean) starts with $[0,1]$ and at each step tests the midpoint. The same interval is valid for the dimension in every open subinterval of the line. For two strictly increasing arguments it uses the [separate rational formula](RationalPairs.lean). Lean proves agreement at every rational threshold, including equality.

## The terminal inequality

The difficulty is the product of two unknowns in the last cost test of Proposition 5,
$$
 J\le (2-d(1+t))Q.
$$
Divide every time, height and cost by the final time $Q$. Time one becomes $u=1/Q$. Write $J'$ for the scaled cost. The inequality becomes $J'+d(1+t)\le 2$, linear for fixed $d$. The permitted interval for $t$ stays unchanged. Its lower endpoint can be irrational.

1. [Scale and unscale the chains](RationalRescale.lean). In particular the terminal bound $a_i\le M_i u$ for some $a_i>0$ forces $u>0$. The first jump or the visit at time one gives $c_j\le Wp$. Its initial floor gives $a_xp\le M_xr$. These two weak inequalities force $r>0$. This avoids a strict boundary in the linear systems.
2. [Store each height](RationalHeights.lean) as a finite maximum of affine forms. A lower bound on a maximum is a disjunction. An upper bound requires all the inequalities. [Record the endpoint and next start](RationalStep.lean) of each jump with their constraints.
3. Each surviving branch gives a closed system in $t$. Take the smallest of $W$ and all remaining upper bounds. This is rational. If any $t$ works then so does this largest candidate, since the endpoint test at $W$ passed and `Permit.between` applies. [The final comparison](RationalTerminal.lean) is exact even if the interval has length zero.
4. [Enumerate the lengths](RationalLengths.lean) using the jump growth bound. The proof of termination uses the coarse bound from Bernoulli's inequality. The calculation stops as soon as a power times the cut exceeds one. Finally [lift the rational data](RationalLift.lean) to the real criterion, including zero rows and the empty list.

## Search

[The search](RationalSearch.lean) first tries the mandatory inequalities. Each remaining clause lists alternatives, of which at least one must hold. A rational point satisfying all the clauses succeeds immediately. Otherwise choose one failed clause and try each of its alternatives in turn. A recursive call has one fewer pending clause. [Separate variables](RationalBlocks.lean) on either side of a disjunction prevent accidental identifications of witnesses.

The [linear solver](RationalRelax.lean) projects one coordinate, solves in the remaining coordinates and [recovers the coordinate](RationalPoint.lean) between its rational bounds. It uses [substitution](RationalPivot.lean) if the coordinate is forced and [Fourier–Motzkin elimination](RationalProject.lean) otherwise. For a long projection without a forced variable, it starts with the fixed part and adds up to two violated constraints per round. After 20 rounds it uses the full projection. This fallback preserves completeness. [Compaction](RationalCompact.lean) merges inequalities with the same normalized coefficients and checks constants. The proof rules out even real witnesses in a failed branch.

## Verification

Use the [portable project](../../product-inputs/joint/README.md#portable-checks) with its cache installed. Run these commands from the paper directory containing `product-spectra.pdf`. Use Python 3.11 or newer.

```sh
base="$PWD/supplement"
spectra="$PWD/formal"
experiments="$PWD/experiments"
d="$base/formal/spectra/decision"
python3 -I -B -W error "$d/verify.py" "$spectra"
python3 -I -B -W error "$d/verify.py" "$spectra" --run "$d/Boundary.lean" --timeout 600 --controls
```

The first command compiles the proof in a new temporary directory and inspects 12 axiom reports. The second adds 24 interpreter tests, a comparison with an independently built target, two kernel replays and five changed questions. The timeout applies only to the interpreter. For the largest test the upper trial can take more than a minute. Rebuild after changing a file. Reusing compiled modules from earlier versions through a hand-built `LEAN_PATH` can give incorrect answers.

## Calculate

[Query.lean](Query.lean) reads one request per line. The first two fields specify either a threshold or the number of bisections. The third is $W$ (ordinary exponent $1+W$). Subsequent fields pair each argument with its prescribed value. Use integers or fractions with positive denominator. Repeat an argument only with the same value. The threshold must be nonnegative and the number of bisections a natural number.

```sh
python3 -I -B -W error "$d/verify.py" "$spectra" --run "$d/Query.lean" --timeout 600 <<'EOF'
test 7/25 4 1=1/2 2=1/4
test 0 4 1=1/2 2=1/10
bounds 10 4 1=3/8 2=1/4 3=1/8
bounds 10 3 1=0 2=1/10
EOF
```

The four results after the build log are `true`, `true`, `[321/1024, 161/512]` and `empty`. The third interval contains $11/35$. For the fourth prescription there is no point satisfying both conditions. The general Lean theorem covers rational inputs. Text parsing and displayed interpreter results are separate checks.

[check_pairs.py](check_pairs.py) checks the output against an independent rational formula on 11,891 inputs. Set `experiments` to the directory containing `spectrum_pairs.py` and `product_profiles.py`. The script skips three inputs of the original grid with arguments outside the ordered domain. It retains five empty cases inside that domain.

```sh
python3 -I -B -W error "$d/check_pairs.py" "$spectra" "$experiments"
```
