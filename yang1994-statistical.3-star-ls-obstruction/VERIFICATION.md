# Verification record

Checked 29 November 2026. This is a **source-reviewed, uncompiled Lean draft**.

## Mathematical and computational checks

`python3 checks/verify.py` passed with exact `Fraction` arithmetic:

- All 1,820 positive four-cell profiles with total from 4 through 16 were built as actual labelled cut metrics. Independent star fitting and pair inner products agreed with the closed formula, including its three sign regimes. The first positive crossing order was 8.
- All 93 explicit family profiles for orders 8 through 100 had the stated positive score.
- Five positive values of ε were checked by constructing the two unrooted binary graphs (14 vertices and 13 edges each), computing all pairwise path distances, and comparing them with the cut arrays.
- The exact star and wrong-tree scores and margin were checked, together with 60 square identities for varied signed pendant vectors.
- The certificate prototype produced an improving edge on the eight-taxon example and a nonpositive-score certificate on a quartet example.

These finite checks corroborate the paper's symbolic proofs; they do not establish the uniform theorems by themselves.

## Source and package checks

- `python3 lean/scripts/sync_submission.py --check` confirmed byte-for-byte copies of all shared definitions and all **19** Challenge/Solution signatures.
- Static inspection found no `sorry`, `admit`, custom `axiom`, `unsafe`, or `native_decide` in the substantive development or Solution. The Challenge has 19 deliberate placeholders.
- A separate research agent reviewed the cone argument, grouped sums, threshold table, concrete tree-distance bridge, square decomposition and scope. Its requested direct candidate-score bridge was added as `split_score_formula` and `labelled_split_score`.
- Nontrivial API names were checked against the pinned Mathlib source. The Lake project and lock-file project names agree; Lean/Mathlib are pinned to `v4.37.0-rc1` and the Mathlib lock revision is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- The metadata passed JSON Schema validation against `formalization.yaml` schema v0.4. Its review and alignment fields explicitly say source-reviewed/uncompiled; no unaudited actual axiom list is asserted.
- Python files passed syntax parsing. The exact certificate example ran successfully. Git whitespace checks passed.
- The six-page PDF was built with pdfLaTeX, rendered and visually inspected. It has no unresolved-reference markers or text blocks outside page bounds. The bibliography was compacted to avoid an otherwise nearly empty last page.
- `python3 checks/package.py --check` checks that the portable ZIP contains exactly the current deliverable files and that every byte agrees with the source tree.

## Not performed

No Lean compilation, kernel proof verification, kernel axiom audit, Comparator execution, Palomar registry submission, independent human review, or exhaustive novelty certification was performed. The CLI is independent Python, not extracted verified code. Pending build commands are in the README. The source question's full p. 340 was not retrieved; the narrower source-fidelity and research boundaries are in `LITERATURE.md`.
