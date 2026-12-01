# Palomar submission preparation

The package follows the reference layout fischer2025-perfect.3-fixing-taxon-extremum.

| Item | Path |
|---|---|
| Paper | docs/paper.pdf |
| Pinned Lean project | lean/ |
| Standalone Challenge | lean/palomar/MinSGTGap/Challenge.lean |
| Solution | lean/palomar/MinSGTGap/Solution.lean |
| Official v0.4 metadata | lean/palomar/MinSGTGap/formalization.yaml |
| Comparator configuration | lean/palomar/MinSGTGap/comparator.json |
| Axiom-audit entry point | lean/scripts/Audit.lean |
| Source archive | submission.zip |
| Integrity manifests | SHA256SUMS and submission.zip.sha256 |

Lean and Mathlib are pinned to v4.37.0-rc1 with the reference manifest. The archive contains all source, the paper, checks, reports, metadata and exact targets. Dependencies and compiler caches are excluded.

Run the reference checker with python3 checks/verify.py. Regenerate exact targets with python3 checks/prepare_submission.py, audit them with python3 checks/audit.py, and rebuild the archive with python3 checks/package.py.

The pinned build and axiom audit passed. Reproduce the checks from `lean/` with `lake build`, `lake build Palomar`, `lake env lean scripts/Audit.lean` and `lake comparator --config=palomar/MinSGTGap/comparator.json`.

Comparator accepted all eleven targets with the default Lean kernel, permitting only `propext`, `Quot.sound` and `Classical.choice`. The shipped configuration also enables NanoDa. The Challenge includes eleven proof holes.

The package is prepared for submission. The formal-scope boundaries are stated in the metadata and PROOF_CORRESPONDENCE.md. No external submission or acceptance is claimed.
