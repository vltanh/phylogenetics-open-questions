# Diagnostic-preserving scale allocation for the AU bootstrap

**Result: Partial.** This answers the fixed-pilot, finite-grid, two-parameter variance optimization inside `shimodaira2002.1`. The full question of choosing statistically valid scales and diagnostics remains open here. General optimal-design theory is prior art; this package is an exact, usable AU specialization with a reviewed proof draft.

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact allocation program](checks/allocate.py), [rational example](checks/example.json), and [pilot AU example](checks/au-example.json).
- [Main Lean theorem](lean/ScaleDesign/Optimality.lean), [independent Challenge](lean/palomar/ScaleDesign/Challenge.lean), and [Solution](lean/palomar/ScaleDesign/Solution.lean).
- [Prior-work audit](AUDIT.md), [formal scope](SUBMISSION.md), and [submission archive](submission.tar.gz).

## What is established

Fix any finite nonempty set of permitted scales, any positive extra cost budget, arbitrary rank-one per-replicate information, positive scale costs and a positive-definite information matrix from protected observations. Some optimal **additional** allocation uses at most two scales. All protected diagnostic counts remain in place. The theorem allows arbitrarily many candidate scales and does not assume that the optimum or its certificate is already supplied.

The concrete proof obtains a minimum by compactness, derives the necessary and sufficient directional certificate, and compresses active score-weighted information vectors on an affine line. Every candidate pair reduces to a ratio of a linear polynomial and a quadratic polynomial. Its optimum occurs at an endpoint or a root of an explicit quadratic. Thus an all-pairs search solves the continuous problem in O(m²) constant-degree algebraic operations for m scales; this is not a bit-complexity claim.

For an optimal pair with per-replicate costs a and b and extra budget C > a+b, shrink the continuous allocation by θ = 1−(a+b)/C, then round both replicate counts upward. This stays within budget and has local variance at most C/(C−a−b) times the continuous optimum, hence at most that factor times the best feasible integer allocation. A one-scale optimum uses one rounding overhead. No assertion is made that the exact integer optimum itself uses only two scales.

In the included rational example, ten replicates are protected at each of three scales and the extra budget is 100. The exact optimum spends `(1850/27, 0, 850/27)` and has variance `81/1090`. Equal extra allocation has variance `183/1820`, larger by a factor of about 1.353. Rounded extra counts `(68, 0, 31)` cost 99 and are within a factor 1.008332 of the continuous optimum. The middle scale retains all ten protected replicates.

## Literature and the remaining problem

The source is [Shimodaira (2002), Appendix remark 6, p.507](https://doi.org/10.1080/10635150290069913). It asks about computationally efficient AU scale design while retaining enough scales to diagnose scaling-law failure.

The optimization is a classical **c-optimal design** problem. [Elfving (1952)](https://doi.org/10.1214/aoms/1177729442) supplies the general geometry, [Harman and Jurík (2008)](https://doi.org/10.1016/j.csda.2008.06.023) give finite-domain computation, and [OptimalDesign](https://cran.r-project.org/web/packages/OptimalDesign/OptimalDesign.pdf) already supports costs and protected runs. This package claims neither a new general support theorem nor the invention of protected-run optimization. The concrete diagnostic-preserving AU specialization, exact solver, proof alignment and explicit rounding guarantee are the deliverables. Priority for the specialization is not established.

The finite-grid information problem is solved in the stated scope. Choosing the admissible scale range, allocating diagnostic power, controlling pilot/model misspecification, jointly optimizing many AU values, finite-sample AU coverage and exact global integer optimization remain outside this result. Keeping diagnostic replicates enables model checking; it does not prove a model correct.

## Run the solver

Python dependencies: `sympy` and `mpmath`. The source/schema checker also uses `PyYAML` and `jsonschema`.

```sh
python checks/allocate.py checks/example.json
python checks/allocate.py checks/au-example.json
python checks/verify.py
python checks/static_audit.py
python checks/build_submission.py
```

The `information` mode accepts one rational `[A,B,D]` triple for each per-replicate matrix `[[A,B],[B,D]]`, one positive rational cost per scale, nonnegative **integer** protected counts, a nonnegative extra budget, and an optional additional baseline matrix. Each candidate matrix must be nonzero, positive semidefinite and rank one. The protected baseline must be positive definite. Duplicate/collinear scales, boundary optima, zero extra budget and a one-scale grid are handled. Fractional protected counts are rejected rather than truncated.

The `au` mode accepts pilot `d,c`, positive relative sample sizes, costs, protected counts and a decimal coefficient precision. It evaluates the two-term model's normal-CDF Fisher coefficients numerically and then treats their rounded rational values as the exact input to the algebraic solver. Its output labels this numerical adapter explicitly: **the global optimality certificate is exact for the supplied rational information; no rigorous normal-CDF error enclosure is provided.** The target is local asymptotic Monte Carlo variance, not phylogenetic coverage.

Output includes exact extra cost weights, a global lower bound and zero-gap optimality certificate, feasible rounded counts, unused budget and a variance ratio. If the budget is too small for the shrink/ceil bound, the program floors counts and reports the exact achieved ratio without a uniform-factor claim. It fails explicitly if its algebraic sign routine cannot resolve a comparison.

## Mathematical and formal verification

The 16 independent Challenge/Solution targets cover all numbered finite-model statements: global certificate necessity/sufficiency and lower bounds, finite affine-line compression, unconditional existence of a two-scale optimizer, pair equations and their degeneracy, information domination and integral rounding. Definitions and target headers match byte-for-byte. The proof library and Solution contain no admissions or custom axiom declarations.

**Lean status: source-reviewed, uncompiled draft.** Elaboration, kernel checking, runtime axiom inspection, Comparator and NanoDa have not run. The Fisher/delta-method statistical interpretation and the Python implementation's refinement are outside the formal model. No Palomar submission or acceptance is claimed.

The executable checks passed three symbolic identities, 32 rational instances against 2,585 independently evaluated integer allocations, 32 rounding cases, 15 many-active compression examples, five degeneracies/boundaries, two end-to-end inputs and six invalid inputs. Independent review added eight rational design instances and 448 dense feasible allocations. The six-page PDF was rendered and visually inspected.

## Credits and license

The-Anh Vu-Le directed this work. OpenAI ChatGPT agents wrote the mathematics, Lean draft, software and manuscript and performed independent source review. No human line-by-line review or source-author endorsement is claimed. Apache-2.0, following the repository license.
