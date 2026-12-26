# Verification

The finite site and transition recursions provide an optimal trace. The paper supplies the enumeration of candidates and the graph interpretation of the switching histories. The finite tests include directed nonmetric costs and distinguish subdivision from unchanged site scoring.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `python3 checks/verify.py` from the package root and `lake build` from `lean/`. The registered statements and metadata accompany [lean/palomar/LinkedParsimony/comparator.json](lean/palomar/LinkedParsimony/comparator.json). The comparison settings are in [checks/integration-evidence/comparator-both.json](checks/integration-evidence/comparator-both.json).

Run `python3 checks/make_submission.py` from the package root to reproduce the archive and checksums.
