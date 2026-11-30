# Palomar submission preparation

The package follows the reference layout fischer2025-perfect.3-fixing-taxon-extremum.

| Item | Path |
|---|---|
| Paper | docs/paper.pdf |
| Pinned Lean project | lean/ |
| Standalone Challenge | lean/palomar/FixedRadiusHardness/Challenge.lean |
| Solution | lean/palomar/FixedRadiusHardness/Solution.lean |
| Official v0.4 metadata | lean/palomar/FixedRadiusHardness/formalization.yaml |
| Comparator configuration | lean/palomar/FixedRadiusHardness/comparator.json |
| Axiom-audit entry point | lean/scripts/Audit.lean |
| Source archive | submission.zip |
| Integrity manifests | SHA256SUMS and submission.zip.sha256 |

Lean and Mathlib are pinned to v4.37.0-rc1 with the reference manifest. The archive contains all source, the paper, checks, reports, metadata and exact targets. Dependencies and compiler caches are excluded.

Run the reference checker with python3 checks/verify.py. Regenerate exact targets with python3 checks/prepare_submission.py, audit them with python3 checks/audit.py, and rebuild the archive with python3 checks/package.py.

Compilation was not required and has not been performed. Before claiming kernel verification, run lake exe cache get and lake build from lean/, then lake env lean scripts/Audit.lean and lake env lake comparator --config=palomar/FixedRadiusHardness/comparator.json.

Comparator permits only propext, Quot.sound and Classical.choice, and NanoDa is enabled. Neither has been executed. Challenge proof holes are intentional; Solution and library proofs have no admissions.

The package is prepared for submission. The result is marked **Claimed**. The formal-scope boundaries are stated in the metadata and PROOF_CORRESPONDENCE.md. No external submission or acceptance is claimed.
