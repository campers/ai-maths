# Maths research

A collection of working papers in number theory, Diophantine approximation and commutative algebra, developed using AI agents and formal verification in Lean.

Each folder contains the paper, citation files, Typst source, Lean proofs and verification instructions.

| Paper | Result | Files |
|---|---|---|
| [Sums of numbers with prescribed irrationality exponents](papers/sumset-counterexample/sumset-counterexample.pdf) | A counterexample to Schleischitz’s Conjecture 2 and a dimension formula for the exceptional set. | [Source and proofs](papers/sumset-counterexample/) |
| [Products of numbers with prescribed irrationality exponents](papers/product-classes/product-classes.pdf) | The product set equals the sumset with zero removed. | [Source and proofs](papers/product-classes/) |
| [Hausdorff dimensions for three uniform approximation exponents](papers/product-spectra/product-spectra.pdf) | Three rational prescriptions suffice to realise every positive algebraic degree. The portable density refinement assumes two analytic estimates. | [Source and proofs](papers/product-spectra/) |
| [Maximal orders of integral matrices and permutations](papers/maximal-orders/maximal-orders.pdf) | The comparison conjectured by Nicolas and two related prime sums. | [Source and proofs](papers/maximal-orders/) |
| [Common values and prime divisors of two maximal orders](papers/double-orders/double-orders.pdf) | Exact doubling. Infinitely many undoubled equalities remain open. Results 3–11 have written proofs. | [Source and proofs](papers/double-orders/) |
| [Components and regular sequences of power sums](papers/power-sums/power-sums.pdf) | Selected four-variable results checked in Lean. [One-page brief](papers/power-sums/power-sums-brief.pdf). | [Source and proofs](papers/power-sums/) |
| [A counterexample to the starlike linearity conjecture](papers/quadratic-star/quadratic-star.pdf) | Nine quadrics. Lean covers Theorem 1. The separate kernel calculations are written arguments. | [Source and proofs](papers/quadratic-star/) |
| [A nonradical Vandermonde ideal in four variables](papers/vandermonde/vandermonde.pdf) | Lean covers the counterexample in Theorem 1. Theorem 2 and the nilpotence index have written proofs. | [Source and proofs](papers/vandermonde/) |

## Verification

[Statement comparison and negative controls](checks/README.md) for the compact sumset counterexample. The two independent checkers rejected the altered dimension. The linked checks concern that statement alone.

Follow the README in each paper’s folder to check its proofs. The [spectra guide](papers/product-spectra/README.md) identifies the two analytic inputs to the density-one refinement and the separate build that supplies them.

Manuscript dates identify editions. Please report corrections and prior work through [GitHub issues](https://github.com/campers/ai-maths/issues).

## Citation

Each [paper folder](papers/) includes a BibTeX entry (`citation.bib`) and a `CITATION.cff` file.

---

Source repository · [github.com/campers/ai-maths](https://github.com/campers/ai-maths)<br>
AI Engineering: Daniel Campagnoli
