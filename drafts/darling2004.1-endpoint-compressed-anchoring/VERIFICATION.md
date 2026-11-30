# Verification record

Date: November 29, 2026. All claims below distinguish source review from kernel verification.

## Executed checks

- **5,120 independent comparisons:** `checks/independent_endpoint_check.py` independently enumerates retained subsets, computes maximal common-adjacency LCBs, enumerates all collinear chains, compresses by endpoints, and solves the resulting small conflict graph. Models have 1–8 anchors, 1–4 genomes, signed permutations, integer scores from -3 through 9, and thresholds 0, 1, 4, and 12. The coordinating agent ran the checker before it was copied into this directory.
- **192 actual DP/solver comparisons:** `checks/verify.py` compares the shipped algorithm with exhaustive retained-subset scoring. These include zero anchors, rational signed scores, heavy singletons, reversed blocks, and several thresholds.
- **1,264 endpoint-value checks:** every DP entry in those cases matches an independently enumerated maximum chain at the same endpoints.
- **2,015 interval-clique checks:** candidate-pair conflicts agree exactly with violations of the exported point-incidence criterion, including touching endpoints.
- **Signed-reference normalization:** an explicit nontrivial signed reference reordering normalizes correctly; exact optimum checks pass before and above its feasibility threshold.
- **22 synchronized formal targets:** `lean/scripts/sync_challenge_defs.py --check` compares exact target headers and full definition/proof replay. The implementation and Solution contain no `sorry`, `admit`, custom axiom, `unsafe`, or `native_decide` declarations. Intentional holes appear only in the Challenge.
- The five-page PDF was built with `latexmk`; the coordinating agent visually inspected every page and found no clipping or unreadable formulas. Official formalization metadata schema v0.4 validation passes, and dependency package pins/toolchain match the reference project. Final archive byte verification is recorded by the reproducible package checker.

## Source-level mathematical review

The coordinating agent independently checked endpoint replacement and signed-score coarsening. A separate agent audited the original Mauve preprocessing scope, MSR/interval prior art, endpoint geometry, and the binary formulation; its report is `REVIEW.md`. Selected Mathlib lemma signatures were checked in the exact pinned source revision, and source-level elaboration risks found during review were corrected. See `THEOREM_MAP.md` for the proof correspondence.

## Not executed or claimed

Lean compilation, kernel verification, runtime axiom inspection, Comparator, NanoDa, formal Python refinement, formal machine-cost analysis, genome-scale performance benchmarking, external Palomar submission, acceptance, and human peer review were not performed. Targeted literature checking does not establish exhaustive novelty. The ordinary source LCB/strip-cover representation is mathematical background; the new finite optimization statements and coarsening-score lemma are the formal targets.

## Reproduction

```sh
python checks/independent_endpoint_check.py
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package.py --check
```

The archive checker compares every member byte-for-byte with the reviewed source payload and verifies the external SHA-256 file. Final archive status is reported by that checker, not inferred from a file merely existing.
