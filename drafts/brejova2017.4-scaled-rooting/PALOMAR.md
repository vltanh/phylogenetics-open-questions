# Palomar submission package

The pinned Lean build passed, and all thirteen Solution targets passed the axiom audit. The following record describes the initial source review.

**Research status: Claimed (solved), `brejova2017.4`.**
**Verification status: source-reviewed and uncompiled.**

Use `brejova2017.4-scaled-rooting/lean` as the project directory.
Lean and Mathlib are pinned to `v4.37.0-rc1`, following the Fischer reference layout.

- Metadata: `lean/palomar/ScaledReconciliation/formalization.yaml` (official v0.4).
- Independent statements: `lean/palomar/ScaledReconciliation/Challenge.lean`.
- Matching proofs: `lean/palomar/ScaledReconciliation/Solution.lean`.
- Comparator configuration: `lean/palomar/ScaledReconciliation/comparator.json`.
- Source mapping: `lean/scripts/targets.json` (13 targets).
- Complete review payload: `submission.zip`; hashes in `MANIFEST.sha256`.

The Challenge copies the canonical definitions and their elementary
well-definedness proofs and leaves only the 13 selected targets as intentional
holes. It imports Mathlib, not the project proof modules.

Executed preparation checks:

```sh
python lean/scripts/sync_interfaces.py --check
python checks/verify.py
python checks/package.py --check
```

Optional future verification, **not executed** in this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ScaledReconciliation/comparator.json
```

The package is prepared for review and submission; it has not been submitted
to an external registry. No acceptance or kernel-verification result is claimed.
