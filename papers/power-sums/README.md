# Components and regular sequences of power sums

Daniel Campagnoli · 27 December 2026 · [Paper](power-sums.pdf) · [One-page summary](power-sums-brief.pdf) · [Typst](source/power-sums.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

## Lean proofs in four variables

Let $p_j=x_1^j+x_2^j+x_3^j+x_4^j$ over the complex numbers. Each question has a separate statement file that imports only Mathlib.

- [Conca, Singh and Soundararajan, Remark 3.3(4)](https://www.math.utah.edu/~singh/publications/conca_singh_soundararajan.pdf#page=11). For $b>2$, the quotient by $(p_2,p_b)$ is a domain that fails integral closure precisely for $b=6k+5$ or $b=12k+8$ with $k\ge1$. See [CSSQuestion](formal/powers/CSSQuestion.lean) and [PrimePowers](formal/powers/PrimePowers.lean). The proof includes the family singled out in [Kumar, Remark 4.10](https://arxiv.org/pdf/1309.1098v2#page=26).
- [Kumar, Question 4.15](https://arxiv.org/pdf/1309.1098v2#page=30). Divide three increasing positive degrees by their gcd. The three power sums fail to form a regular sequence exactly when all three resulting numbers are odd or the resulting triple is $(1,2,5)$. See [KumarQuestion](formal/powers/KumarQuestion.lean) and [FourPowers](formal/powers/FourPowers.lean).

Section 3 explains why primality determines whether the curve splits. The proofs of Table 1 for arbitrary pairs, the geometry in §§3–6 and the general forms of Theorems B–E appear in the manuscript. The [Lean guide](formal/powers/README.md) lists the formal results and verification commands.

[quadric_prime_iff](formal/powers/PrimePowers.lean) proves the primality criterion by the algebraic argument in §§13–14.

## Supplementary Lean proofs on weighted recovery

Fix positive real weights $w_1,\ldots,w_n$ and more than $n$ distinct positive exponents with gcd one. For a generic complex tuple $(x_1,\ldots,x_n)$ the sums $\sum_i w_i x_i^j$ at those exponents determine the tuple up to permutations that preserve the weights. The number of labelled solutions equals the number of such permutations. For equal weights it is $n!$.

[PowerSums.lean](formal/powers/PowerSums.lean) proves the recovery and counting statements. The same verifier checks these proofs and the four-variable results. For the earlier field-generation theorem see [Dvornicich and Zannier](https://doi.org/10.1016/j.aim.2009.06.021).

## Finite-field checks

The [script](experiments/power_sum_components.py) compares Table 1 with all 36 pairs $1\le a<b\le9$ and 31 further pairs listed in `EXTRA`. The [saved results](experiments/power_sum_components.csv) give the resultant degree, the number of factors and the sorted factor degrees for each pair.

Run from this directory with Python 3 and `Singular` on your path. The saved results use Python 3.14.6 and Singular 4.4.1 (build 44105) with seed 1. To select another installation, append `--singular PATH`.

```sh
python3 -I -B -W error experiments/power_sum_components.py
```

A successful run prints `All 67 projections agree with Table 1 and power_sum_components.csv.` To recompute the rows without reading the saved CSV, append `--csv`. The script writes the rows to standard output.

To install the tested Singular package in a separate environment with Micromamba, use the following commands with Python 3 on your path.

```sh
micromamba create -n power-checks -c conda-forge singular=4.4.1.5
micromamba run -n power-checks python3 -I -B -W error experiments/power_sum_components.py
```

Over $\mathbb F_{1009}$, project from $(1,7,13,41)$ using the coordinates $(t,1+7t,x+13t,y+41t)$. The script checks that the center misses both surfaces, eliminates $t$ and factors the resultant. The factors must reconstruct the resultant, have multiplicity one and account for its full degree $ab$. Each factor must have a smooth rational point. This last test rules out a further split over the algebraic closure of the finite field.

All 67 degree lists matched. The proof over the complex numbers is independent of this calculation.

Two earlier choices were inconclusive. At $(a,b)=(4,12)$ the center $(1,2,3,5)$ gave a repeated factor. At $(2,32)$ over $\mathbb F_{241}$ the search found no smooth rational point on the degree-64 factor.

## Rebuild the PDFs

From this directory, use Python 3.14 and the [pinned dependencies](source/requirements.txt). The last command replaces both PDFs in this directory.

```sh
python3.14 -m venv .venv
.venv/bin/python -m pip install -r source/requirements.txt
.venv/bin/python -I -B -W error source/build.py
```

Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and proof code.
