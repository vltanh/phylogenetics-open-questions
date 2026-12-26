# Palomar submission package

Status: **Partial research result; source-reviewed, uncompiled Lean draft**.
This package has not been submitted to Palomar and no acceptance is claimed.

## Coordinates

- Repository: `vltanh/phylogenetics-open-questions`.
- Branch: `research/szabo2016-hd-permutation-20261129`.
- Project directory: `szabo2016.1-hd-permutation-tests/lean`.
- Comparator config: `palomar/HDPermutation/comparator.json`.
- Metadata: `palomar/HDPermutation/formalization.yaml`.
- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Challenge imports Mathlib only and contains independently copied definitions.
Solution imports the proof library. The synchronization script checks the
definitions, theorem interfaces, and Comparator target list. Only Challenge
theorem bodies contain intentional proof placeholders.

## Reproduce and review

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 checks/static_audit.py
python3 lean/scripts/sync_submission.py --check
```

Lean compilation was not required and has not been run. A reviewer may execute:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HDPermutation/comparator.json
```

The first command fetches pinned dependencies. The Comparator command follows
the reference layout. [Comparator's official migration note](https://github.com/leanprover/comparator#deprecation)
states that `lake comparator` is part of Lean core from v4.35.0, so no separate
Lake package dependency is required by this v4.37.0-rc1 project. The optional
execution still requires its normal operating-system sandbox and the configured
NanoDa runtime; this package does not alter those requirements. No executed
axiom audit is claimed.

## Archive

`checks/package.py` builds `submission.zip` deterministically, writes per-file
hashes to `manifest.json`, and records the archive hash in `submission.sha256`.
It excludes build caches, bytecode, and LaTeX auxiliary files. The archive
contains the paper source/PDF, proof sources, independent statements, metadata,
prototype, independent checks, license, and review records. Rebuilding the
archive and checking the manifest is part of final validation.

The artifact is ready for a submission review workflow. It is not a claim of
kernel verification, scientific peer review, historical priority, or external
service acceptance.
