# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/NeighborConditioning/comparator.json`

The stability theorem requires KKT fits for both data vectors. The certificate targets distinguish a feasible proposal from a verified optimum, with the inverse energy controlling coefficient error.

The synchronizer compares the definitions and theorem headers in the library with the independent interface. Run `python lean/scripts/sync_palomar.py --check` and `python checks/validate_package.py` from the package root.
