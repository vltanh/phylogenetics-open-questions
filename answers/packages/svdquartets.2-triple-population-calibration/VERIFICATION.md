# Verification

The Lean statements use finite JC kernels, exponential integrals and the inverse moment map. The pair inverse takes a calibrated common rate as input. The manuscript invokes coalescent sampling consistency for larger taxon sets. The finite tests check the moment formulas and their numerical inversion.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `python3 checks/verify.py` from the package root and `lake build` from `lean/`. The registered statements and metadata accompany [lean/palomar/TripleCalibration/comparator.json](lean/palomar/TripleCalibration/comparator.json). The comparison settings are in [checks/integration-evidence/comparator-both.json](checks/integration-evidence/comparator-both.json).

Run `python3 checks/make_submission.py` from the package root to reproduce the archive and checksums.
