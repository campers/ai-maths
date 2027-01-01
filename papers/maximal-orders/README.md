# Maximal orders of integral matrices and permutations

Daniel Campagnoli · 28 December 2026 · [Paper](maximal-orders.pdf) · [Typst](source/maximal-orders.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

Let $g(n)$ be the largest order of a permutation on $n$ letters and $G(n)$ the largest finite order of an invertible $n$ by $n$ integer matrix with integer inverse. Both logarithms are asymptotic to $\sqrt{n\log n}$. Their difference is asymptotic to $\log\log n$.

## Results checked in Lean

- **Theorem 1.** $G(n)/g(n)=(\log n)^{1+o(1)}$, as conjectured by [Nicolas after Theorem 2, p. 177](https://www.impan.pl/shop/en/publication/transaction/download/product/82933#page=3).
- **Theorem 2.** Both sums in [Nicolas, Lemma 10, p. 194](https://www.impan.pl/shop/en/publication/transaction/download/product/82933#page=20) are asymptotic to $(x/\log x)\log\log x$.

The [statements](formal/ComparisonQuestion.lean) include bounds for the errors, valid for sufficiently large arguments. [Nicolas.answer_comparison](formal/NicolasProof.lean) proves both results, including attainment of the two maxima. The [Lean guide](formal/README.md) gives the source revisions and commands for checking the proof from the definitions of the two groups.

## Further results in the paper

The written proofs give a sharper rounding bound for both groups (§7), a limiting law under logarithmic sampling (§§9–12), failure of convergence under uniform sampling (§13) and a stronger pointwise bound (§§15–17). In particular the exponent in Theorem 1 does not give a constant $C$ with $G(n)/g(n)\sim C\log n$. The [companion paper](../double-orders/) treats exact equality at a common price.

## Computations and PDF

Run these commands from this paper’s directory. The tests use Python assertions. I used Python 3.14.6 and the pinned packages below.

```sh
python3.14 -m venv .venv
.venv/bin/python -m pip install -r experiments/requirements.txt -r source/requirements.txt
.venv/bin/python -I -B -W error experiments/landau.py
.venv/bin/python -I -B -W error experiments/landau_rounding.py
.venv/bin/python -I -B -W error experiments/landau_distribution.py
.venv/bin/python -I -B -W error source/build.py
```

The first calculation reproduces the 18 intervals in Nicolas’s appendix through 50,000. It compares the quotients exactly on $25{,}000\le n\le50{,}000$, finding the minimum at 27,275 and the maximum at 27,966. The second tests the signed rounding construction. The third certifies $U(10^6)=254159$ and $V(10^6)=326293$ by interval arithmetic, evaluates the variance and simulates a finite sum. The simulation uses seed 287381. The last command replaces the PDF with a fresh build of the 24 pages.

Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and proof code.
