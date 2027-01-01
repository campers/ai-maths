# A nonradical Vandermonde ideal in four variables

Daniel Campagnoli · 27 December 2026 · [Paper](vandermonde.pdf) · [Typst](source/vandermonde.typ) · [BibTeX](citation.bib) · [CFF](CITATION.cff)

[Fröberg and Shapiro, Conjecture 2, p. 77](https://journals.msp.org/mscand/article/download/348/347/379#page=5) predicts that the reduced Schur ideal is radical if its zero set has dimension at least two. The list $(0,1,3,6,9)$ contradicts the prediction. Inverting all coordinates and pairwise differences preserves the counterexample.

- [VandermondeQuestion](formal/vandermonde/VandermondeQuestion.lean) gives the five normalized sublists, the polynomial identities defining the quotients, the dimension bound and the radical membership test. It imports only Mathlib.
- [VandermondeExample](formal/vandermonde/VandermondeExample.lean) proves Theorem 1. Evaluation on a plane gives the dimension lower bound. Evaluation in the dual numbers detects a nonzero nilpotent.
- Theorem 2 gives two generators. The intersection has degree 28. Twelve planes occur once and eight occur twice. Section 3 gives the written proofs of the decomposition and the nilpotence index.

[Lean setup, targets and replay](formal/vandermonde/README.md)

## Rebuild the PDF

From this directory, use Python 3.14 and the [pinned dependencies](source/requirements.txt). The last command replaces the PDF in this directory.

```sh
python3.14 -m venv .venv
.venv/bin/python -m pip install -r source/requirements.txt
.venv/bin/python -I -B -W error source/build.py
```

Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and proof code.
