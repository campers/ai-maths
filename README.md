# A counterexample to Schleischitz’s sumset conjecture

**Daniel Campagnoli** · [Statement](Challenge.lean) · [Proof](Solution.lean) · [Companion preprint, pp. 2–3](https://github.com/campers/ai-maths/blob/d6acfcccb2acac3a8956ce99a6ecf5708305e2f7/papers/sumset-counterexample/sumset-counterexample.pdf)

How large is the set of reals that cannot be written as a sum of two numbers with prescribed irrationality exponents? [Schleischitz, Conjecture 2, p. 12](https://doi.org/10.1007/s00025-023-02000-7) predicts Hausdorff dimension zero for each pair, with the two exponents chosen independently from $[2,\infty]$. The large-exponent assumption in Theorem 3.4 applies to that theorem alone. The conjecture also appears on [p. 11 of arXiv v5](https://arxiv.org/pdf/2002.08228v5#page=11).

## The compared theorem

Write $W_t$ for the reals with irrationality exponent exactly $t$. The single target, `ExactSums.common_obstruction`, gives a compact $F\subseteq W_7$ of Hausdorff dimension $1/7$ such that, for every **finite real** $s\ge 7$,

$$
F\subseteq\mathbb R\setminus(W_2+W_s),\qquad
\dim_H\bigl(\mathbb R\setminus(W_2+W_s)\bigr)\ge 1/7.
$$

The same set works for both $(2,7)$ and $(2,30)$. Each refutes the conjecture. The bound measures the size of a subset of the complement. Exact dimensions, the infinite endpoint, products and sums of three classes lie outside the compared statement.

[Challenge.lean](Challenge.lean) uses only Mathlib. Its local definition follows equation (6), p. 6, and Definition 1, p. 7. An exponent is the least upper bound of the orders attained infinitely often by distinct rationals in lowest terms, with a weak inequality. Rational inputs have exponent one. An unbounded set of orders has no finite least upper bound. Addition is pointwise in the real line and the complement is relative to that line. [RationalOrders.lean](RationalOrders.lean) proves agreement at finite exponents at least two with the strict, arbitrarily-large-denominator definition used in the construction.

## Proof

[ScaleSpectrum.lean](ScaleSpectrum.lean) constructs a family by nested intervals, with the size estimate proved in [WideSize.lean](WideSize.lean). At parameters $w=7$ and $\theta=6$, the dimension is $(2\theta-w)/((\theta-1)w)=1/7$. Each point $z$ has, at every scale $T\ge1$, a rational approximation $p/q$ with $T<q\le CT^6$ and error at most $q^{-7}$. The equality $\theta=w-1$ gives exact order seven.

[ScaleMatching.lean](ScaleMatching.lean) compares one of these approximants with a good approximation to the proposed second summand. At $r=2$ the sufficient threshold in Lemma 2 is $2(1+12/5)=34/5<7$. The difference is rational or has exponent greater than two. Thus the set excludes all the proposed representations. Monotonicity gives the claimed bound.

The denominator comparison adapts [Marques, Proposition 10.1](https://arxiv.org/pdf/2611.07177v1#page=29), which constructs a single translate for Liouville inputs. A single missing number would allow a zero-dimensional complement. The finite-input argument and positive-dimensional construction are the parts at issue here. The literature search did not establish priority.

## Reproduction

Use the pinned Lean toolchain and Lake manifest. On Linux with bubblewrap, from a fresh checkout, run the comparator without a previous build.

```sh
lake comparator --paranoid
```

For a development build in a separate checkout use `lake exe cache get` and `lake build +Challenge +Solution`. The deliberate placeholder in Challenge declares the question. Solution does not import it. The proof uses only `propext`, `Classical.choice` and `Quot.sound`. It assumes no external dimension estimates or numerical certificates.

The fifteen supporting modules come from the [companion Lean development](https://github.com/campers/ai-maths/tree/d6acfcccb2acac3a8956ce99a6ecf5708305e2f7/papers/sumset-counterexample/formal). The proof here specializes its family directly. Daniel Campagnoli directed the project. AI agents developed the mathematics, wrote the paper and Lean proofs, and ran the checks. See [formalization.yaml](formalization.yaml) for scope and provenance. The [MIT licence](LICENSE) covers this proof snapshot. Linked papers and dependencies retain their own terms.
