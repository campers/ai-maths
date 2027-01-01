# Products of numbers with prescribed irrationality exponents

Daniel Campagnoli · Version 1 · 29 December 2026 · [Paper](product-classes.pdf) · [Typst](source/product-classes.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

Write $W_t$ for the irrationals of irrationality exponent $t$ and $W_\infty$ for the Liouville numbers. [Schleischitz’s Problem 5](https://arxiv.org/pdf/2002.08228v5#page=11) asks for a product analogue of his [Theorem 3.4](https://arxiv.org/pdf/2002.08228v5#page=10) on sums. For every $2\le r,s\le\infty$,

$$
W_rW_s=(W_r+W_s)\setminus\{0\}.
$$

For any finite $m$ with $2\le m\le\min(r,s)$, the product contains every $W_u$ with $2\le u\le m$. The omitted set has zero Hausdorff measure in dimension $2/m$. This bound is sharp. Holding one exponent at $m$ and letting the other increase through finite values makes the dimension of the omitted set tend to $2/m$.

| Product | Missing values |
|---|---|
| $W_r W_r$ | Zero |
| $W_2 W_6$ | Exactly the rationals |
| $W_2 W_7$ | A set of Hausdorff dimension $1/6$ |
| $W_2 W_{30}$ | A set of Hausdorff dimension $169/225$ |
| $W_2 W_\infty$ | A Lebesgue null set of Hausdorff dimension one |

## Argument

Reciprocation preserves irrationality exponent. To represent $z\ne0$, find $x\in W_s$ such that $zx\in W_r$. The factors are $1/x$ and $zx$. The construction alternates between forcing rational approximations to $x$ and to $zx$. Lemma 3 counts how many possible choices one must discard when many pairs lead to the same rational slope.

Sections 2–7 prove the uniform bound and its sharpness directly. Section 9 uses the [addition theorem](../sumset-counterexample/sumset-counterexample.pdf) to identify the product with the sum off zero and compute the exact dimension for each pair. The proof directory includes all 37 required addition modules from version 3.

## Verification

[ProductQuestion.lean](formal/ProductQuestion.lean) states the product problem independently of its proof. [ProductProblem.lean](formal/ProductProblem.lean) proves the uniform inclusion and Hausdorff bound. [ProductSharp.lean](formal/ProductSharp.lean) constructs one compact set of irrationals of dimension greater than $d$ missed by every sufficiently large finite partner order, for each $0<d<2/r$. [ProductAgreement.lean](formal/ProductAgreement.lean) obtains the same limit from the exact classification. The [Lean guide](formal/README.md) maps the other statements to their proofs. The [axiom report](formal/audit.txt) covers 275 declarations including [`Sumsets.product_theorems`](formal/ProductSummary.lean).

For a represented number, consider all the choices of one factor in any open interval. With $r\le s$, the [Hausdorff dimension](formal/ProductSize.lean) is $2/s$, and the [packing dimension](formal/ProductPacking.lean) is one. This includes $s=\infty$, when the Hausdorff dimension is zero. Lean checks both claims, the deletion assertion of Theorem 5 and the [packing measure definition](formal/ProductPackingQuestion.lean) used in §7.

With [Elan](https://github.com/leanprover/elan), Git and Python 3.11 or newer, run the following from this directory.

```sh
export LEAN_NUM_THREADS=4
python3 -I -B -W error formal/verify.py --cache
out=$(mktemp -d)
python3 -I -B -W error formal/verify.py --export "$out/products.ndjson"
python3 -I -B -W error formal/compare.py "$out/products.ndjson"
```

The export check uses the Lean kernel, con-ron, con-leche and Nanoda. The final command tests statement identity with 73 changes to dependencies and one change outside them. For a shorter check run `formal/verify.py --lean-only` with Python after fetching the cache.

To check the uniform bound and sharpness in isolation, run `python3 -I -B -W error formal/verify.py --direct` after fetching the cache. The temporary project contains 51 modules. It includes shared estimates for rational approximations and leaves out the exact sumset theorems and the comparison between products and sums.

## Rebuilding the paper

The [build script](source/build.py) uses the bundled fonts and checks the ten pages and ten section bookmarks.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r source/requirements.txt
.venv/bin/python -I -B -W error source/build.py
```

Daniel Campagnoli directed the project. AI agents developed the arguments, wrote the paper and Lean proofs, and ran the checks.
