# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/RateCurvature/comparator.json`

Lean proves the distinct-zero upper bound for arbitrary finite supports, the two-rate phase diagram via the roots and odds, a rational witness, a positive-support tail bound and the rate-lattice reduction. Multiplicities, sharpness and smooth densities are manuscript arguments. Sturm isolation and certificate checking are external.
