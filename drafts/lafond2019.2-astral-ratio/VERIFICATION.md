# Verification record

Research and source review: 29 November 2026. This record distinguishes executed checks from formal verification that has not been run.

## Executed exact checks

| Check | Result |
|---|---|
| `python checks/verify.py` | PASS; 15 literal graph instances, from 5 to 22 taxa |
| Quartet frequencies and optimum formulas | All four-subsets of every checked graph; shortest-path distances independently recover the three quartet resolutions |
| Allowed split obstruction | Every input edge split inspected; the central split is absent and the crossing splits are exactly the relocation splits |
| Exact restricted and unrestricted optimization | Subset dynamic programming on 9 instances with at most 10 taxa; both optimal costs equal the formulas |
| Boundary cases | Includes `k=3`, no stationary taxa, one-leaf outside blocks, and positive stationary blocks |
| Strengthened finite bounds | 294 exact rational checks for `3≤k≤100` at `t=1,k,k²`; verifies the full strict inequality chain and the `2−3/k` corollary |
| Original no-stationary family | 97 exact integer ratio inequalities |
| `python checks/verify_smallcharts.py` | PASS; independent adjacency graphs and four-point distances |
| Bounded diagram coverage | All 25 valid diagrams, 30 individual leaf moves, 12 ordered pairs of alternative resolutions, and 35 block distributions |

The ratios printed in the graph report are display values. Every assertion used for verification is an integer or exact rational equality/inequality. The quantitative tests are diagnostics; the universal bounds have polynomial proofs in the paper and Lean source.

The labelled `D`-comb order and designated last `D` leaf in the graph check match the literal Lean construction. Pruning and relabeling in the Lean library reduce arbitrary-size trees to bounded diagrams; the four-taxon verification is not a restriction of the main theorem to a fixed total number of taxa.

## Mathematical and source review

The originating agent derived the split obstruction and counts. The coordinating agent independently reviewed binary hierarchy maximality, quartet determinacy, the rooted comb/pruning representation, support enumeration, optimum arguments, and the quantitative polynomial expansion. A second agent supplied the actual support-to-tree restriction bridge and the support/four-subset equivalence. A third supplied literal forced quartet states, the additional support excluding nonfirst relocation splits from equality, and the stronger finite ratio estimate. The latter two agents cross-reviewed the geometry and final theorem interfaces.

The formal candidate domain is a valid literal binary tree with the complete common leaf set, rooted at a designated external taxon. Eligibility quantifies over every cluster of that candidate and requires membership in the union of actual input clusters. Structural induction proves that every candidate resolves each quartet, so the internal fallback state never occurs in the actual search space. No supplied cost formula, arbitrary quartet profile, or assumed crossing witness replaces these geometric hypotheses.

Topological equality is equality of the complete cluster family after choosing the common outgroup. Ordered left/right constructor syntax is not a biological distinction. The supremum statement is represented by a universal finite-`k` upper bound together with actual positive-cost profiles within every positive rational epsilon of that bound. This is the equivalent characterization used in the manuscript's proof.

## Package checks

The exact commands and machine-readable static receipts accompany the package:

- `lean/scripts/sync_challenge_defs.py --check`: all 85 declarations in the independent definition closure agree with the proof library.
- `checks/source_audit.py`: compares all 13 target signatures against the library and both interfaces; scans all 19 proof modules and Solution for proof holes, custom axioms, and unsafe/external declarations; checks independent Challenge imports and intentional target-hole count.
- `checks/check_submission.py`: validates the v0.4 metadata schema, target alignment, pinned manifest, module headers, root license, and package size limits.
- `checks/package_submission.py --check`: verifies every archived source byte, deterministic archive contents, and SHA-256 manifest.

The five-page manuscript passed a two-pass pdfLaTeX build, Poppler rendering, and visual review of every page. The final LaTeX log has no warnings or overfull/underfull boxes. The final source and target counts are in `checks/source_audit_results.json` and `checks/submission-review.json`.

## Not executed

- Lean elaboration, compilation, or kernel replay.
- The commands in `lean/scripts/Audit.lean`.
- Comparator or NanoDa.
- A Palomar submission or external peer review.
- A human line-by-line mathematical review.

Thus `axioms: []` in metadata means no custom axiom declarations occur in the supplied proof source; it is not a kernel dependency report. The permitted standard axioms in the Comparator configuration have not been checked by running that tool. The source review and exact finite computations do not justify calling this a compiled or kernel-verified formalization.

## Scope

The exact mathematical scope is the original input-split union, complete binary input trees on common taxa, and deterministic quartet disagreement. Later augmented split heuristics and probabilistic consistency are outside the theorem. See `docs/proof-map.md` for the statement correspondence and `RESEARCH.md` for further questions.
