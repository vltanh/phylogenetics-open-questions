# Prepared Palomar handoff

- Question: `allman2011-clades.6`.
- Project path: `allman2011-clades.6-merger-history-invariants/lean`.
- Challenge: `palomar/CladeHistories/Challenge.lean`.
- Solution: `palomar/CladeHistories/Solution.lean`.
- Comparator: `palomar/CladeHistories/comparator.json`.
- Metadata: `palomar/CladeHistories/formalization.yaml` (schema v0.4).
- Paper: `../docs/paper.pdf` and `../docs/paper.tex`.
- Targets: **30**, exact copied definitions and theorem headers.

The package is ready for formal validation and submission preparation, not already accepted or externally submitted. Source proofs have been reviewed but **not compiled**. Challenge holes are intentional; implementation and Solution have no proof admissions or custom axioms. The configured permitted axioms are only `propext`, `Quot.sound`, and `Classical.choice`.

Before submitting, build the pinned project, execute `scripts/Audit.lean`, and run the actual Comparator with NanoDa enabled. See the README for commands. Preserve the explicit finite-model boundaries in the metadata. The source question remains partial.

The coordinating PR records the immutable Git revision and the reproducible submission archive/checksum. This directory must remain the sole question directory of that PR.

The deterministic `submission.zip` contains this full directory, including its license and manifest. Check it with `python checks/build_submission.py --check`; checksum: `submission.zip.sha256`. Python checks use the pinned dependencies in `checks/requirements.txt`.
