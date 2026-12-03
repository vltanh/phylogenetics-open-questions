# Verification record

**Status: mathematical and Lean source review completed; Lean uncompiled.**

This record distinguishes executable finite checks, source review and kernel checking. No `lean`, `lake build`, executable Lean axiom audit, Comparator/NanoDa run or external Palomar submission was performed.

## Independent executable checks

`python3 checks/verify.py` passed with these counts:

| Check | Count |
| --- | ---: |
| Connected chain/biconvex cover-family graphs | 90 |
| Connected recognition-family graphs | 116 |
| Independently enumerated exact cover optima | 90 |
| Adaptive-query transcript couplings | 3,232 |
| Finite randomized mixtures | 204,020 |

The graph checks cover baseline and every single insertion for `2 ≤ p,q ≤ 4` in the cover family and `1 ≤ p,q ≤ 4` in the recognition family. Cover optima are computed by exhaustive choices on one side, then all forced vertices on the other. Biconvexity is checked by enumerating orders, independently of the order formulas used in Lean. The code also checks connectivity, nested neighborhoods where claimed, and exactly one changed entry.

The query check enumerates all 202 binary query trees of depth at most two on two cells. It checks all oracle pairs for transcript stability, then all pairs of those trees at five distinct rational seed weights. These are regression checks of the proof ingredients, not proofs for arbitrary graph sizes or query trees.

## Exact interfaces and package checks

`python3 lean/scripts/sync_interfaces.py --check` passed. The independent Challenge contains the exact shared definitions from `Defs.lean`, and all ten Challenge/Solution target signatures agree with the proof library. The Solution uses the corresponding library proofs. Intentional theorem holes appear only in the Challenge.

`python3 checks/check_package.py` passed. It checks:

- The six proof/Solution/audit source files contain no admission, added-axiom or unsafe declarations after comment removal.
- The metadata validates against the included official `formalization.yaml` v0.4 schema, and its ten targets agree with the Comparator configuration.
- Every manifest hash and ZIP member matches its on-disk source, the ZIP CRC check succeeds, and the archive checksum agrees.
- Rebuilding the archive in memory reproduces its bytes exactly.

The source token scan is supplementary. The supplied executable Lean axiom audit is the stronger subsequent check; it has not been run. The metadata's permitted standard axioms are not a claim that an executed dependency audit has established them.

## Mathematical and Lean source review

The research agent and a separate review agent inspected the graph constructions, matching certificates, induced-six-cycle obstruction, adaptive transcript induction and finite weighted-sum argument. The reviewer checked the relevant finite-sum/cardinality APIs against the pinned Mathlib source. Review added explicit decidability proofs to the four Boolean graph oracles and explicit `BigOperators` scope openings. The independent Challenge and Solution were then regenerated.

No mathematical defect remained in that review. Source inspection cannot exclude a Lean elaboration or kernel-checking failure. Such failures must be repaired before calling the formal result kernel verified.

The paper and `docs/PAPER_LEAN_MAP.md` state the exact boundary: the new numbered graph/query/cardinality results are formal targets; the cited positive algorithms, direct edge counts, asymptotic interpretations and final approximation-output postprocessing are explanatory applications. Randomized targets use a finite seed set with arbitrary nonnegative real weights. The oracle supplies individual adjacency entries, without exact edge count, degrees, neighbor lists or a convex order.

## Manuscript review

The five-page PDF was built with two pdfTeX passes using the installed LaTeX packages and a locally regenerated format. All five pages were rendered and visually inspected. A table-spacing issue was corrected and its final page rendered and checked again. The final log has no overfull/underfull box or unresolved-reference warning. Text, formulas, links and reference entries are legible, with no clipping or overlap.

## Research-status checks

The ordinary adjacency-list result is explicitly credited as **answered in the literature** in the paper, README, handoff and metadata. The repository audit includes main, all fetched branch trees, all commit history and the available 286-PR snapshot, with no previous substantive attempt for this question found. The catalogue's existing bibliographic note is disclosed. See `research/AUDIT.md` for exact searches and source links.

The result is labelled **Claimed (input-model characterization)**. It does not establish a new end-to-end phylogenetic reconstruction algorithm, nor rule out one from stronger input representations. No independent human verification, source-author endorsement or publication-priority guarantee is asserted.
