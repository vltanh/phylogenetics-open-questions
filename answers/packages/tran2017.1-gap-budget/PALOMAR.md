# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/GapBudget/comparator.json`

Lean models exact rational draws, whole-row interpolation, rendered words and the width closure. It enumerates each rectangular alignment with its width, proves the binomial counts and proves optimality of an archive covering the sweep. The fixed-width block result takes a score with all other rows fixed. Source interpretation, sparse implementation and iterator costs are paper arguments.

Run `python3 scripts/validate_package.py` from the package root to check the manifest, archive, target signatures and schema. Use `python3 scripts/package.py` to rebuild the archive.
