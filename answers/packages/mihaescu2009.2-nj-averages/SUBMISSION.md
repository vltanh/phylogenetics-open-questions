# Standalone Palomar source

The archive includes the manuscript, the exact Python implementation and checks, and the Lake project. Use `sha256sum -c submission.zip.sha256` to check the archive and `python -B checks/build_submission.py` to rebuild it. The manifest records the payload digests.

The Lean toolchain is `leanprover/lean4:v4.37.0-rc1`. Mathlib is locked at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. See `lean/lake-manifest.json` for transitive pins. The numeric checks use the Python standard library.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](lean/palomar/NJAverages/comparator.json) specifies the registered declarations and allowed axioms. Challenge contains theorem signatures as tasks. Solution imports the proofs.

Lean verifies shift invariance, the shared and disjoint score identities, preservation of the absolute row budget, the half-weight bound, the outlier reduction formula, and the nonnegative row-budget cherry step for at least five active groups given the true score witnesses. The manuscript proves the tree-metric witnesses, history and quartet cases, the full one-outlier and signed recovery theorems, and the certificate and sharpness results.
