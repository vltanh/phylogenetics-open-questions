# Review record

Status: **source-reviewed, uncompiled**. Date: **29 November 2026** (client date).

## Mathematical review

The research agent and coordinating agent separately checked the raw book metric, projection signs, quadratic moment coefficients, intercept clipping, guard conversion, cancellation of degree-seven stationary terms, and finite candidate coverage. The proof explicitly handles every distinct ordered pair. Horizontal/vertical orientations are separate, and the compactness argument covers escaping intercepts without assuming a branch infimum is attained.

The global proof uses actual metric formulas, not an assumed abstract projection oracle. It normalizes arbitrary affine lines, classifies normalized frames, proves attainment on a compact frame set, maps each model back to frames, and compares a finite union of feasible branch candidates. Pair-plane isometry, affine path distance, endpoint coverage and finite interval recovery are explicit.

Source review checked the Mathlib APIs used for polynomial derivatives, finite extrema, local minima/Fermat's theorem, connected-domain zero derivatives, product compactness and attained compact-set minima. All new numbered paper results are linked to public Lean targets. Source review does not establish elaboration or kernel validity.

## Concrete issues resolved

- Replaced reliance on the original paper's endpoint-ball argument with an independent compactness proof.
- Included horizontal limits with `s → 0` and `b ~ ±h/s`, not only the spine limit with bounded intercept.
- Restricted global comparisons to distinct page pairs and explained the positive-coordinate BHV chart boundary.
- Made raw metric/regime equivalence and the finite candidate proof concrete.
- Treated zero weights, empty inputs, zero-height data, coincident boundaries, isolated feasible slopes and identically zero stationary polynomials.
- Removed fixed exact-refinement iteration limits.
- Added exact algebraic equality using gcd root counts in overlapping isolating intervals; deduplicated algebraically equal domain roots before choosing interval samples.
- Added an exhaustive-regime executable mode matching the formal reference family and regression comparisons with arrangement pruning.
- Exposed the boundary degree-five bound as a public theorem, alongside the global degree-six bound.
- Generated the Palomar Solution as a full proof replay against its own copied definitions, avoiding aliases across fresh `Sample` structures.

## Executable verification

`checks/verify.py` records:

- 1,800 exact inequalities against independently evaluated raw book costs.
- 180 direct numerical minimizations for the projection formula.
- 70 exact moment expansions and symbolic stationary-degree cancellation.
- Exact algebraic equality, sign, resultant-value and close-rational comparisons.
- Constant/infeasible branches, repeated guards and singleton feasible domains.
- Eight exact full-solver fixtures, including weighted Euclidean PCA and the three-page example with optimum 7.
- Three exact comparisons of pruned and exhaustive regime search.

The exact tests passed. Numerical checks are supporting evidence only. No claim that finite regression tests verify the solver on every input is made.

## Formal verification boundary

The library and independent Solution contain no intentional `sorry`, `admit`, custom `axiom`, or `unsafe` declarations. The Challenge intentionally contains 35 `sorry` statement holes. Static auditing checks exact statement signatures, complete independent replay, balanced namespace/section nesting, paper/result counts, metadata schema, toolchain pins, root package identity and whitespace. All eight PDF pages were rendered and visually inspected; there were no unresolved references, overfull boxes or clipped content.

Lean compilation, elaboration, `#print axioms`, Comparator and Nanoda have **not** been run. The listed standard axioms are permitted expectations, not the output of a kernel audit. No external Palomar submission or service acceptance is claimed.
