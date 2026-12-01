# Verification record

## Mathematical and source review

The proof was checked against the original GTM definition, including its optimization direction and its explicit use of unblended mergers. The original qualitative warning and the previously published root-distance identity are credited. The new bound counts **global** splits; it does not incorrectly treat subset-tree splits as fixed global splits.

The formal construction uses a reference taxon only to orient edge splits. Complementation is proved injective on the relevant subsets, and the two orientation classes are separated by reference-taxon membership. The complete difference is proved before its cardinality is taken. Both constraint restrictions are recovered explicitly. Rooting and merge injectivity exclude hidden duplicate topologies. Equal-cardinality optimality proves uniqueness of the guide. The strict size bound on every non-bridge side proves uniqueness of the centroid, so the infinite iteration theorem has no unresolved tie case. `extremalSequence_valid` supplies an actual execution.

A separate OpenAI Codex agent independently reviewed the paper and all five substantive Lean modules. It found no mathematical blocker in the literal split difference, restriction and attachment uniqueness, sharp caterpillar witnesses, centroid uniqueness, or nonvacuous all-iterations result. It confirmed that the standard graph/hierarchy correspondence, binary edge count and published GTM optimization theorem are explicit background. This was a mathematical and source review, not Lean execution or human review.

## Checks performed

- `python checks/verify.py`: passed. Counts are recorded in `checks/verification.json`.
- `python checks/merger.py --example 5 7`: returned FN 8, RF 16, normalized RF 8/9 and 77 distinct unblended mergers.
- `python lean/scripts/sync_submission.py --check`: 17 target declarations and exact copied definitions passed static checks; no admissions, custom axioms, unsafe declarations or native decision shortcuts in the proof library or Solution.
- Mathematical APIs used in the draft were checked against the pinned Mathlib source, revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- The Palomar metadata was validated against the official v0.4 JSON schema included in `checks/`.
- The five-page PDF was rebuilt with two LaTeX passes and all five rendered pages were visually inspected. There are no unresolved references or overflowing text.
- `python checks/package.py --check`: all source hashes, archive members, the ZIP integrity test and deterministic reconstruction passed.

## Checks not performed

Lean compilation, elaboration, kernel replay, execution of the axiom audit, Comparator and NanoDa have **not** been run. Static source correspondence and exact graph checks do not establish any of those results. No human mathematical review, external publication priority certification, Palomar submission or acceptance is claimed.

## Formal boundary

The paper and Lean use the same finite split model, including explicit caterpillar hierarchies and full set differences. The graph-to-hierarchy correspondence and binary edge-count formula are standard background. The FN/cardinality results in the library are unconditional for their stated finite objects; the application to native GTM uses the published optimization theorem. The executable Python code is independently checked, not extracted from Lean.
