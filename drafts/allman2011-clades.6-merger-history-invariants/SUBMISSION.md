# Prepared Palomar handoff

- Question: `allman2011-clades.6`.
- Project path: `drafts/allman2011-clades.6-merger-history-invariants/lean`.
- Challenge: `palomar/CladeHistories/Challenge.lean`.
- Solution: `palomar/CladeHistories/Solution.lean`.
- Comparator: `palomar/CladeHistories/comparator.json`.
- Metadata: `palomar/CladeHistories/formalization.yaml` (schema v0.4).
- Paper: `../docs/paper.pdf` and `../docs/paper.tex`.
- Targets: **30**, exact copied definitions and theorem headers.

The package is ready for formal validation and submission preparation, not already accepted or externally submitted. All 30 original targets pass the pinned build, target axiom audits, NanoDa and Lean. The enforcing whole-library audit checks 389 declarations with standard axioms only. Challenge holes are intentional; implementation and Solution have no proof admissions or custom axioms. The configured permitted axioms are only `propext`, `Quot.sound`, and `Classical.choice`.

Replay with the pinned build, `scripts/FullAudit.lean` and the actual Comparator with NanoDa enabled. These checks have passed; source hashes bind the execution receipt to the delivered files. See the README for commands. Preserve the explicit finite-model boundaries in the metadata. The source question remains partial.

The coordinating PR records the immutable Git revision and the reproducible submission archive/checksum. This directory must remain the sole question directory of that PR.

The deterministic `submission.zip` contains this full directory, including its license and manifest. Check it with `python checks/build_submission.py --check`; checksum: `submission.zip.sha256`. Python checks use the pinned dependencies in `checks/requirements.txt`.
