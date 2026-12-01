# Verification record

Recorded 29 November 2026. The result is a source-reviewed mathematical and Lean draft, **not a compiled or kernel-verified formalization**. No check described below invokes Lean, Lake, Comparator, or NanoDa.

## Mathematical and source review

The coordinating agent and an independent agent reviewed the private-pair construction, exact continuation quotient including zero-opening degeneracies, sufficient-memory lower bound, ordinary timestamp characterization, and literal profile-merge recurrence. `REVIEW.md` records the independent audit. The final finite-window statement uses repeated nonempty columns that are transparent to the selected pair; every history column contains a residue. It does not rely on empty alignment columns.

The final Lean library, independent Challenge, and full-source Solution include those edits, the within-profile event-preservation proofs, and explicit decreasing measures for the recursive minimization. Relevant finite-product, cardinality, sum, and timestamp APIs were inspected in the exact pinned Mathlib source. This inspection does not guarantee elaboration or kernel acceptance.

`THEOREM_MAP.md` maps all five numbered paper results to 23 submission targets. The proof source does not assume the substantive projection, private-state, quotient, or merge-optimality conclusions as hypotheses. The full biological FS+ correspondence is explicitly outside the proved model.

## Exact executable checks

`python checks/verify.py` uses independent projected pair scores and literal merge enumeration. The final results in `checks/results.json` are:

| Check | Cases |
|---|---:|
| Projected-history scores | 20,440 |
| Private-state programs | 2,283 |
| Directional opening/quotient assignments | 1,728 |
| Ordinary reachable-state transitions | 1,319 |
| Profile instances | 2,324 |
| Enumerated candidate merges across those instances | 23,436 |
| Equal-window examples with nonempty columns | 101 |

All pass with exact integer arithmetic. Ordinary state counts for zero through four rows are 1, 1, 3, 13, and 75. The CLI example returns total cost 6 with traceback `DLLD`. The nonempty-window strengthening preserves the number of window cases; it changes the witnesses checked. Finite checks supplement the unrestricted proofs and are not a substitute for them. The Python implementation has not been formally refined into Lean.

## Static package checks

`python checks/static_audit.py` checks the following:

- The generated Solution and Challenge match the current source generator byte for byte.
- The proof library and Solution contain no proof admissions, added axiom declarations, unsafe declarations, `native_decide`, or `implemented_by` overrides after comments are removed.
- The Challenge alone contains 23 deliberate proof holes, one for each configured target; both standalone files import only Mathlib.
- The 23 metadata targets agree with the comparator configuration.
- `formalization.yaml` validates against the vendored official v0.4 schema from `mathlib-initiative/formalization.yaml`.
- Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The configured standard-axiom ceiling is not a reported result of executed dependency inspection. `lean/scripts/Audit.lean` is supplied for that later step.

## Manuscript and archive

The five-page PDF was regenerated from `docs/paper.tex` with pdfLaTeX, cross-references were resolved, and all pages were rendered and visually inspected. The final LaTeX log has no unresolved references or overfull/underfull box warnings. Equations, the formalization table, and bibliography fit their pages.

The coordinating agent separately reviewed the complete manuscript and all pages of the preceding six-page layout, and independently validated the metadata against the official v0.4 schema. The final five-page layout changes line spacing only; its complete visual check was performed by the preparing agent.

`checks/package.py` builds `submission.zip` with fixed member timestamps and an exact SHA-256 payload manifest. Its `--check` mode verifies every archive member byte for byte against the working files and verifies `submission.sha256`. Caches, build outputs, and render intermediates are excluded. The Apache-2.0 license is included. This is a prepared submission package; no external Palomar submission has occurred.

## Remaining validation

Compilation, kernel validation, actual axiom reporting, Comparator/NanoDa execution, and human peer review remain pending. No source-author endorsement or exhaustive historical novelty certification is claimed. `CHECKPOINT.md` records the main unresolved research task: proving a faithful relationship between legal biological codon events and the specified ghost-transparent histories.
