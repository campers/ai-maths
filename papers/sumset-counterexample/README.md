# Sums of numbers with prescribed irrationality exponents

Daniel Campagnoli · Version 3 · 28 December 2026 · [Paper](sumset-counterexample.pdf) · [Typst](source/sumset-counterexample.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

Write $W_t$ for the irrationals of irrationality exponent exactly $t$ and $W_\infty$ for the Liouville numbers. [Schleischitz’s Conjecture 2, p. 12](https://doi.org/10.1007/s00025-023-02000-7) predicts that the numbers missing from $W_r+W_s$ have Hausdorff dimension zero for every pair of exponents. The following three values are exact.

| Sumset | Dimension of the omitted set | Lean theorem |
|---|---:|---|
| $W_2+W_7$ | $1/6$ | [`seven_exact`](formal/ExactSums.lean) |
| $W_2+W_{30}$ | $169/225$ | [`thirty_exact`](formal/ExactSums.lean) |
| $W_2+W_\infty$ | $1$ | [`liouville_pair`](formal/Sumsets.lean) |

For $2\le r\le s$ with $r$ finite, the sum covers the line if $r=s$. For $r<s\le r(r+1)$ it omits exactly the rationals. For $s>r(r+1)$ the omitted set has positive dimension and zero Hausdorff measure at that dimension. Theorem 1 gives the exact formula, including $2/r$ when $s=\infty$.

[Corollary 5](formal/TripleSums.lean) identifies the numbers that admit **every** pair of exponents. They are precisely the elements of $W_2+W_\infty$. This one set has full Lebesgue measure, even though its complement has Hausdorff dimension one.

The same corollary answers [Problem 4, p. 12](https://doi.org/10.1007/s00025-023-02000-7) of the published article. Any three of the classes, chosen independently and allowing repetitions, sum to the whole line.

The journal references were checked on 1 January 2027. [The accepted manuscript, p. 11](https://arxiv.org/pdf/2002.08228v5#page=11) has the same conjecture.

## Proof

A real $z$ is missing precisely when there exist $t>r$ and $K>0$ with $t(1+K)<s$ such that every sufficiently large real $P$ admits integers $u,v$ satisfying

$$
1\le v\le P^K,\qquad |z-u/v|\le(Pv)^{-t}.
$$

If $x$ has exponent $s$, subtracting a good approximation to $x$ from one to $z$ forces $z-x$ to be rational or to have exponent greater than $r$. If the condition fails, a construction in nested intervals produces both summands. It uses one prime denominator at each step.

For the [short counterexample](formal/Counterexample.lean), take $w=7$ and $\theta=6$ in Theorem 3. The resulting compact set consists of numbers of exponent seven. It has dimension $1/7$, and none of its points is a sum of a number of exponent two and a number of exponent seven. The same compact set misses $W_2+W_s$ for every finite $s\ge 7$, including $s=30$. Either example disproves the conjecture. The first row of the table gives the dimension of the entire omitted set.

## Verification

The [Lean guide](formal/README.md) maps the paper to the source files and explains how to check just the counterexample or compare the full proof with its statement. [SumsetQuestion.lean](formal/SumsetQuestion.lean) and [SumsetCriterion.lean](formal/SumsetCriterion.lean) state the questions independently of the proof. The final declaration is [`Sumsets.complete_result`](formal/TripleSums.lean). The [audit](formal/audit.txt) lists the declarations and their axioms.

From this directory with [Elan](https://github.com/leanprover/elan), Git and Python 3.11 or later, fetch the dependencies and check the proof.

```sh
LEAN_NUM_THREADS=4 python3 -I -B -W error formal/verify.py --cache
LEAN_NUM_THREADS=4 python3 -I -B -W error formal/verify.py
```

## Rebuilding the paper

The [build script](source/build.py) uses Typst’s bundled fonts and checks all thirteen pages and eleven section bookmarks. The recorded build used Python 3.14.6.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r source/requirements.txt
.venv/bin/python -I -B -W error source/build.py
```

Daniel Campagnoli directed the project. AI agents developed the arguments, wrote the paper and Lean proofs, and ran the checks.
