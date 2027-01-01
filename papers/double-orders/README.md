# Common values and prime divisors of two maximal orders

Daniel Campagnoli · 28 December 2026 · [Paper](double-orders.pdf) · [Typst](source/double-orders.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

Write $g(d)$ for the greatest order of a permutation on $d$ letters and $G(e)$ for the greatest finite order in $\mathrm{GL}_e(\mathbb Z)$. Infinitely many distinct integers have the form $G(e)=2g(d)$. The positive dimensions $d$ and $e$ can differ.

## Theorem 1 in Lean

[Nicolas, pp. 182–183](https://www.impan.pl/shop/en/publication/transaction/download/product/82933#page=8) asked about equality at a common price $\rho$. For each group, maximize $\rho\log m$ minus the cost of realizing order $m$, choosing the largest $m$ in a tie. Put $\rho=e^z$. For every sufficiently large $T$, the set of $z$ in $[0,T)$ where the matrix maximizer is twice the permutation maximizer has length at least $T/250$.

[DoublingQuestion.lean](formal/DoublingQuestion.lean) defines the two costs, the tie rule and the intersection of the two ranges. [Nicolas.answer_doubling](formal/AnswerDouble.lean) proves the length bound and the infinite intersection. The [Lean guide](formal/README.md) gives replay commands. The proof uses neither the prime number theorem nor independence of logarithms.

## Common orders without doubling

Does $G(e)=g(d)$ hold for infinitely many distinct values? This remains open. The [table](experiments/common-orders.csv) gives 350 distinct examples. It specifies very large integers by their prime powers.

- Each row represents $2^{j+1}$ times the odd part of the indicated maximizer at $\rho_j=2^j/\log 2$. Section 2 gives the prime thresholds. The label `both` means that the two odd parts coincide.
- There are 332 rows of that kind. At five further prices the odd parts differ by a first power, and at four they differ by a change from $p$ to $p^2$. Each of these nine prices gives two common orders. The last columns specify $p$ and the higher exponent.
- For example, the two rows at $j=4$ have valuation 5 at 2. The matrix odd part contains one more factor of 109 than the permutation odd part. The two rows specify different common orders.

The arguments beyond Theorem 1 are written proofs. The exact limiting proportions in §§5, 15–16 use the stated independence of logarithms. The estimates at equal dimension in §§8–12 use the rounding theorem in [the comparison paper, §7](../maximal-orders/maximal-orders.pdf). The external theorem and numerical certificates have separate checks.

## Computations and PDF

Run these commands from this paper’s directory. The tests use Python assertions. I used Python 3.14.6 and the pinned packages below.

```sh
python3.14 -m venv .venv
.venv/bin/python -m pip install -r experiments/requirements.txt -r source/requirements.txt
.venv/bin/python -I -B -W error experiments/superchampions.py --last 15 --survey 1024
.venv/bin/python -I -B -W error experiments/dyadic_prices.py --end 1024
.venv/bin/python -I -B -W error experiments/dyadic_overlaps.py
.venv/bin/python -I -B -W error experiments/square_exchanges.py
.venv/bin/python -I -B -W error experiments/order_divisibility.py --limit 200000
.venv/bin/python -I -B -W error experiments/nicolas_gaps.py
.venv/bin/python -I -B -W error experiments/common_orders.py --check experiments/common-orders.csv
.venv/bin/python -I -B -W error source/build.py
```

The price survey covers $4\le j\le1024$. The square-switch test also verifies that the two prime sums differ by exactly 65,536 throughout the interval at $j=28$. The overlap calculation checks the bound in Proposition 10. The integer program finds 7,680 cases of divisibility for $2 \le n \le 200{,}000$. The table check regenerates every row and verifies the exchanges at the four square switches. To print the table use `common_orders.py --csv` in place of the check. The last command replaces the PDF with a fresh build of the 26 pages.

Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and proof code.
