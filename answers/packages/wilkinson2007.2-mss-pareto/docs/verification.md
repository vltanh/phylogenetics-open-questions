# Verification report

## Mathematical and computational checks

| Check | Outcome |
| --- | --- |
| Canonical input trees and common outgroup | Three binary ingroup trees; all inputs display `01|2`; target displays `02|1`. |
| Full-mask finite cover | 2,752 rows; 6,560 partial rows across all masks. |
| Initialization and semantic join closure | All six singleton cases and all 33,388 disjoint join cases checked exactly. |
| Full MSS score | Unique target 54; runner-up 56. Individual target costs `(22,8,24)`. |
| Rooted ingroup-only score | Unique target 36; runner-up 38. Root retained. |
| Complete weight cone | All 2,752 cost differences satisfy one of the two explicit nonnegative integer certificates. 2,732 selected scale-95 cases and 20 scale-65 cases. Coefficient sums are positive off target. |
| Independent representation | Leaf insertion gives 945 binary trees; all internal-edge contractions give 2,752 trees. Literal graph BFS independently reproduces scores and triplets. |
| Independent cone review | Parent agent rechecked both identities and all coefficient signs using its graph-BFS costs. |
| Distance from target | Maximum computed distance 42; the formal result states the upper bound only. |

Reports are `checks/exact_report.json` and `checks/independent_graph_report.json`. Both programs use integer arithmetic and the Python standard library, with no external solver.

## Formal proof review

The proof quantifier is over arbitrary valid `Tree` presentations, not indices of a preselected list. `tree_covered` is proved by structural induction from `table_leaf` and `table_join`. `candidate_covered` specializes to the full mask. The optimizer theorem and cone theorems then apply the finite facts to every candidate. A second agent reviewed this route and found no concrete mathematical issue.

Definitions, tree literals, cost vectors, gap thresholds, triplet directions, contraction flags and all four weight inequalities were compared between the paper, scripts and Lean source. The independent Challenge is generated from the exact canonical definition block. Its eight signatures match the canonical theorems and Solution wrappers byte for byte. A source-token scan excludes admitted proofs, custom axioms and native evaluation from all implementation files. Eight deliberate placeholders appear only in the Challenge.

Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` build both `MSSPareto` and `Palomar`. The eight audited Solution declarations each depend only on `propext`, `Quot.sound`, and `Classical.choice`. The default Comparator checks the independent Challenge and Solution. Both NanoDa and the Lean default kernel accepted all eight targets.

The finite proofs use `decide +kernel` over explicit lists. The join check tests ordered disjoint pairs and lifts to both orders by commutativity. A balanced index reduces lookup time and checks equality of the requested family at the leaf. The score and dual-cone check verifies separate subtrees of the full-mask index. The Python generator reproduces the retained split families and the independent graph program reproduces the scores and cone counts.

## Paper alignment

| Paper | Canonical declarations |
| --- | --- |
| Theorem 1: conflicting unique optimum and strict consensus | `pareto_counterexample`, `exact_optimizer`, `all_tree_gap`, `starred_counterexample` |
| Lemma 2: structural cover | `tree_covered`, `candidate_covered`, `table_leaf`, `table_join` |
| Theorem 3: exact weight cone and uniqueness | `exact_weight_cone`, `exact_unique_weight_cone`; identities in `pairing_nonnegative` and `pairing_positive` |
| Proposition 4: rooted ingroup robustness | `rooted_exact_optimizer`, `table_rooted_gap`, `target_scores` |
| Proposition 5: distance bound | `target_distance_bound` |

The ordinary-graph interpretation of retained binary refinements is explained in the paper, not encoded as a separate graph-equivalence theorem. The formal count 2,752 is a certificate-list length; a graph-topology count is independently computed. The rational-weight multiplicity interpretation is explanatory arithmetic, not an additional numbered formal theorem.

## Artifact checks

The manuscript was built as a six-page PDF and every page rendered and visually inspected. All equations, tables and references were checked for legibility. The metadata was validated against the official `formalization.yaml` v0.4 JSON Schema. The submission archive and SHA-256 manifest were checked after packaging. These checks do not imply external submission or human peer review.
