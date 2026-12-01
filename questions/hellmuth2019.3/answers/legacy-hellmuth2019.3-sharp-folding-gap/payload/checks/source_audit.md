# Source, novelty and proof audit

Prepared 29 November 2026 (America/Chicago). This is an agent source review, not a Lean compilation or a human review.

## Exact catalogue target

`hellmuth2019.3`, family “Reconstruction and reconciliation from multiple input trees”, asks about properties and minimality of species networks obtained from event-labeled gene trees through MUL-trees and foldings. The present draft gives the exact worst-case hybrid-vertex approximation behavior of the specific construction in the source: factor s and additive gap s−1 when the optimum is positive. Other folding choices, other metrics and a full characterization of all possible output networks remain outside this result.

Primary source: [Hellmuth–Huber–Moulton, 2019](https://doi.org/10.1007/s00285-019-01414-8), [complete author PDF](https://ueaeprints.uea.ac.uk/id/eprint/71822/1/paper.pdf), arXiv:1812.09002v2. Read Definitions 1, 2, 5, 7, 8, 9, 10; Propositions 3–4; and Section 10 (Outlook).

## Duplicate and later-work check

The main-branch row was open with empty known/drafts/works fields before this addition. Exact-ID GitHub PR search for `"hellmuth2019.3"`, all states in `vltanh/phylogenetics-open-questions`, returned no results immediately before packaging. Related `hellmuth2019.1` is already worked on and was excluded. No previously worked-on exact question was selected.

Searches covered `"TreeNet-reconciliation" "minimum" hybrid`, `"TreeNet-reconciliation" "minimal" network`, the exact article title with 2024/2025, folding and approximation terms, and the original author publication listings. A second, stronger search engine was used to check coverage. The searches returned the primary article and related reconciliation work; no later paper establishing this exact terminal-folding sharp-gap result was identified. This is a documented search, not a guarantee of novelty or an exhaustive citation-index review. The pre-existing source gives existence/feasibility, which is credited and not presented as new.

Primary pages checked include the [author publication list](https://math-inf.uni-greifswald.de/institut/ueber-uns/mitarbeitende/hellmuth/publications/) and [From event-labeled gene trees to species trees](https://link.springer.com/article/10.1186/1471-2105-13-S19-S6). The latter concerns species-tree reconciliation and does not supply the exact approximation theorem asserted here.

## Model correspondence

| Source ingredient | Representation and check |
|---|---|
| Definition 1, planted networks | `Graph`, `Valid`; duplicate-free parent/child lists, exact adjacency equivalence, increasing rank, root/top/leaf/internal degree checks |
| Hybrid-vertex objective | `hybridCount`; `actual_indegree` proves the parent-list length equals the count of actual incoming neighbors |
| Multi-arcs | Excluded consistently from the optimization domain and formal model; output N* is the source's multi-arc-free output |
| Binary Q², indices i≤j | `Speciation` includes `Fork x x`, `Fork x y`, and `Fork y y`; both child images must also be strict descendants |
| Source R1–R3 for this input class | `Realizes` and `PairReconciles`; every root duplication maps to an actual arc, and ancestry is propagated along literal directed paths |
| Definition 8, binary well-behavedness | `WellBehaved` requires unequal child species sets; no replacement by an assumed triplet-compatibility axiom |
| Definition 7, input MUL-tree | Two actual species-labeled binary subtree copies with one duplication root; each species has two distinct leaf occurrences |
| Definition 5, terminal-arc fold | Explicit `FVertex` graph retains the internal gene vertices and merges the two final arcs per species, creating one hybrid and one leaf per species |
| Definition 10 cleanup on this family | Each monochromatic non-leaf region is the singleton terminal hybrid; replacement is an isomorphic graph, proved directly in the manuscript and checked independently by Python |
| Generic N* upper-bound application | Definitions 5/10 preserve terminal hybrids, and source Props 3–4 supply validity/feasibility; the graph-theoretic terminal bound itself is proved in Lean draft |

The generic source folding and cleanup algorithms are not reimplemented in Lean. Their identification with this explicit family and the application interface for arbitrary inputs are disclosed in the paper and metadata. No source feasibility theorem is disguised as a new result or as a custom Lean axiom.

## Mathematical proof review

1. Distinct terminal hybrids own distinct leaves because leaves have indegree one.
2. The incompatible core triples are AB|C and BC|A. Adding shared outgroups preserves their obstruction and keeps exactly two occurrences of every species.
3. The folded graph has s hybrids, two distinct parents per hybrid, and no repeated arcs; all other internal vertices remain binary.
4. The candidate network has one hybrid above B and displays/realizes both core triples. Shared outgroups extend both input copies using one common comb.
5. Zero hybrids force unique parents. Ancestors of a common target are comparable; targets separated by distinct first children are incomparable. In particular self-separation is impossible, so full Q² reduces to cross-child separation in the zero-hybrid case. The two incompatible triples then give a literal reachability contradiction.
6. The lower bound quantifies over all finite multi-arc-free valid networks, not a restricted network family. Binaryness is required only of the explicit witnesses.
7. Count s versus optimum one attains both the universal factor s and additive gap s−1.

An independent coordinating agent reviewed these steps and the manuscript. The source check caught a narrower initial cross-child-only predicate; it was corrected before packaging to retain the source's self-separation alternatives. Static cleanup also replaced an invalid membership-proof transitivity expression by explicit singleton equalities and made arithmetic recursion termination obligations explicit.

## Verification boundary

- Complete proof scripts: yes, with no proof holes or custom axioms in the library or Solution.
- Challenge placeholders: exactly two, deliberately used for standalone comparison targets.
- Literal graph finite checks: passed for species counts 3–15, plus all three base rooted binary trees.
- Definition/header identity checks: performed by the included scripts.
- Metadata: validated against the official v0.4 JSON schema; see `schema_audit.json`.
- PDF: five pages rendered and visually inspected after the final substantive edits.
- Lean build/kernel verification: not run.
- Comparator/Nanoda/compiled axiom audit: not run.
- Human line-by-line review or original-author endorsement: not obtained.

This status is “Draft” in the catalogue, not “Verified”.
