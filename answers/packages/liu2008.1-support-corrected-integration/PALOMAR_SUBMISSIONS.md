# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The [comparison settings](lean/palomar/BestSupport/comparator.json) name the Challenge and Solution modules. Run `lake build` from `lean/` and `python3 checks/verify.py` from the package root.

Run `python3 lean/scripts/sync_submission.py --check` to compare the source copies. The local builder `python3 checks/package.py` checks the interface and writes the archive with its SHA256 checksum.
