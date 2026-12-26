# Conditional HD motif tests

Use `lean/palomar/HDPermutation/comparator.json` for the independent Challenge and Solution. The Challenge imports Mathlib and copies the required definitions. The Solution applies the corresponding library theorems.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Run the checks from the package directory.

```sh
python -B lean/scripts/sync_submission.py --check
python -B checks/static_audit.py
python -B checks/verify.py
python -B checks/package.py --check
cd lean
lake build HDPermutation Palomar
lake env lean scripts/Audit.lean
```

The deterministic archive contains the paper, sources, metadata and checks. The archive verification compares the payload and hashes to the package files.
