# A counterexample to the starlike linearity conjecture of Simis and Ramos

Daniel Campagnoli · 27 December 2026 · [Paper](quadratic-star.pdf) · [Typst](source/star.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

[Simis and Ramos, Conjecture 11.2.15, p. 378](https://doi.org/10.1515/9783110640694) asks whether an isomorphism after reduction suffices for starlike linearity under a quadratic Gröbner basis hypothesis.

Nine quadrics define the example over any field. The map from the symmetric algebra of differentials to the tangent star algebra induces an isomorphism on reductions. The kernel contains a nonzero element of symmetric degree four and base degree one. Its square is zero. The four components have dimensions 4, 4, 3 and 3. The example leaves the equidimensional and integral cases open.

Lean verifies Theorem 1 in [StarComparison](formal/star/StarComparison.lean). Sections 4–8 give the written proof of Theorem 2, which computes both kernels.

The [integer checks](experiments/quadratic_star.py) use only Python’s standard library. They test polynomial identities and normal forms and verify that removing either degree-five leading term changes the Hilbert series of the monomial quotient in the test. Run them from this directory.

```sh
python3 -I -B -W error experiments/quadratic_star.py
```

[Lean setup, targets and replay](formal/star/README.md)

## Rebuild the PDF

From this directory, use Python 3.14 and the [pinned dependencies](source/requirements.txt). The last command replaces the PDF in this directory.

```sh
python3.14 -m venv .venv
.venv/bin/python -m pip install -r source/requirements.txt
.venv/bin/python -I -B -W error source/build.py
```

Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and proof code.
