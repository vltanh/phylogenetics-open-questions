# Verification

The finite partition identities and the work bound apply to the component recurrence. The manuscript derives the tree interface, the transform implementation and the bit complexity. The independent tests compare reconstructed optima with literal rooted trees.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `python3 checks/verify.py` from the package root and `lake build` from `lean/`. The registered statements and metadata accompany [lean/palomar/TripletMin/comparator.json](../lean/palomar/TripletMin/comparator.json). The comparison settings are in [checks/integration-evidence/comparator-both.json](../checks/integration-evidence/comparator-both.json).

Run `python3 checks/make_submission.py` from the package root to reproduce the archive and checksums.
