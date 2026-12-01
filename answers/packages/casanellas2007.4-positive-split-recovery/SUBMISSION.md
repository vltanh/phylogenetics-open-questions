# Palomar handoff

Question `casanellas2007.4`; **Partial**, with positive group-based recovery credited as a literature answer. No new theorem or external submission is claimed.

Repository-relative project: `casanellas2007.4-positive-split-recovery/lean`.

Comparator configuration: `lean/palomar/PositiveSplitRecovery/comparator.json`.

Metadata: `lean/palomar/PositiveSplitRecovery/formalization.yaml`.

Challenge/Solution: the corresponding `.lean` files in the same directory. There are 22 target statements. The definitions are copied independently and all theorem headers are identical to the library. The comparator permits only `propext`, `Classical.choice`, and `Quot.sound`, with NanoDa enabled.

`submission.zip` contains this complete package, excluding the archive/checksum themselves and TeX intermediates. `MANIFEST.sha256` records every payload file. Rebuild with `python checks/package.py`; verify byte identity with `python checks/package.py --verify`.

## Completed

Mathematical/source cross-review, independent rational hidden-state computations, copied-definition/signature checking, source admission scan, official v0.4 schema validation, PDF rendering/visual review, and deterministic archive verification.

## Not run

Lean elaboration/build, kernel verification, executed transitive axiom audit, Comparator, NanoDa, external registry submission, and independent human review.

This is a prepared handoff for those remaining validators, not a certification of their success. Run `lake build`, then `lake env lean scripts/Audit.lean`, then the comparator from the pinned project. Resolve any elaboration issues before formal submission. The only deliberate proof placeholders occur in the Challenge.
