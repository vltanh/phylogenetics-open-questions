# Local verification and archive

Use `answers/packages/maple.3-sparse-insertion-likelihood/lean` in the repository or `lean` within `submission.zip`. The Challenge and Solution declare the same targets in separate modules. The formalization metadata and Comparator configuration are under `palomar/SparseInsertion/`.

The library and Solution build with Lean and Mathlib pinned to `v4.37.0-rc1`. The axiom audit permits only `propext`, `Quot.sound` and `Classical.choice`. The Challenge imports Mathlib and contains the deliberate proof placeholders. The Solution imports the proof library independently.

Start in the package directory.

```sh
python3 checks/verify.py
python3 checks/verify_sources.py
cd lean
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
lake env lean scripts/Audit.lean
```

The first audit rejects unexpected dependencies throughout the library and Solution. The second lists the axioms of the registered implementation theorems.

Comparator and NanoDa require separate execution with their sandbox prerequisites. From `lean/`, run the following command.

```sh
lake env lake comparator --config=palomar/SparseInsertion/comparator.json
```

From the package directory, `python3 checks/build_submission.py` builds `submission.zip`, verifies the payload hashes in `MANIFEST.json` and writes `SHA256SUMS`. The archive contains the paper and proofs. The full MAPLE inference question remains open.
