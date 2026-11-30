# Verification record

## Mathematical and source review

The authoring agent checked the exact source order and NC1–NC5 conditions, the root/leaf assignments, the first-outside-H interpretation of source Algorithm 3, and the credited reconstruction/size results. A second AI agent independently reviewed `PROOF_REVIEW.md`, `Covers.lean`, `Completion.lean`, and the deterministic implementation's phase costs; no mathematical flaw was found. Its suggestion to prove that Algorithm 3's extra head/nonempty guards are redundant is implemented by `parent_head_guards` and `exact_source_algorithm3`.

Lean proof text was reviewed for the actual inference structure, theorem signatures, explicit parameter flow, finite-set API usage, source-order cases, scan indices, and head/fibre equalities. Review is not Lean elaboration or kernel checking. The project has **not been compiled**. The prepared axiom audit and comparator have **not been run**. No human review is claimed.

## Independent executable checks

`checks/verify.py` independently constructs the full source order, tests every possible intermediate pair to compute the Hasse graph, and follows the literal source Algorithm 3 parent climb. It compares this with both a mask-based scan implementation and the production bitstring/trie implementation.

The recorded run in `checks/results.json` contains:

| Check | Result |
|---|---:|
| Exhaustive compatible systems on 1 taxon | 1 |
| Exhaustive compatible systems on 2 taxa | 3 |
| Exhaustive compatible systems on 3 taxa | 52 |
| Additional compatible systems on 4–9 taxa | 360 |
| Total systems | 416 |
| Reticulation vertices over all systems | 1,172 |
| Reproducible random seed | 196033 |

For each system, both fast implementations reproduce the exact Hasse and completed edge sets. Independent actual-graph checks verify root, taxon leaves, acyclicity, reachability, degree constraints, and the original `(S,H)` encoding by recomputing descendant leaves and strict-descendant leaves via vertex deletion. The exact pointer-write count is also checked. A supplementary all-vertex dominator calculation agrees with the scan tree; this observation is not claimed as an additional paper theorem.

The 360 larger systems are generated examples, not an exhaustive enumeration and not a uniform random sample. Finite checks supplement the mathematical argument and cannot certify the universal result.

## Packaging and document checks

`checks/check_package.py` checks standalone challenge imports, literal shared-definition synchronization, equal challenge/solution theorem headers, exact configured target names, absence of proof admissions/custom axioms outside the intentional challenge, and the metadata schema when its two small Python dependencies are available. The included schema is the official formalization.yaml v0.4 schema.

The five-page PDF was built from `docs/paper.tex`, extracted for text checks, and all pages were rendered and visually inspected. Submission checksums cover the substantive source artifacts. Archive creation excludes Python caches and LaTeX auxiliary files.
