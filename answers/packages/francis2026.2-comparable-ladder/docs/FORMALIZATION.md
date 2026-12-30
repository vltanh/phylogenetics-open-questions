# Proof map

[Theorem 10](paper.pdf) concerns arbitrary members of the class. The [network model](../lean/ComparableLadder/LadderDefs.lean) uses natural numbers as vertex identifiers, a strictly increasing rank on arcs and a finite leaf set. The root and all arc endpoints are reachable. The normality predicate includes the tree-child condition and the exclusion of shortcuts, near-stacks and incomparable near-siblings. A triple is displayed if a root path to the excluded label avoids the paths from one common vertex to the paired labels. The manuscript explains this path criterion in terms of switchings.

[Agreement and isomorphism](../lean/ComparableLadder/ReduceDefs.lean) use distinct labels for comparisons and a permutation preserving root, labels and all arcs. The induction constructs a label-preserving isomorphism. Its converse transports the path witnesses. The direct visibility formula, recognition with one representative and the recurrence for displayed triples are formal statements. The implementation, its time and space bounds, finite graph encoding and census are outside Lean.

The [switched-tree model](../lean/ComparableLadder/Defs.lean) for Theorem 1 and Corollary 2 uses labels 0 through 3 for the core. Attached trees have distinct labels from 4 upwards. Equality of rooted trees permits child swaps. The manuscript supplies the interpretation of the core switchings and normality and nonisomorphism of the grafted graphs.

The table follows [Comparator order](../lean/palomar/ComparableLadder/comparator.json). Names belong to `ComparableLadder`.

| Paper | File | Declaration | Scope |
| --- | --- | --- | --- |
| Theorem 1 | [Collision](../lean/ComparableLadder/Collision.lean) | `core_collision` | Equality of displayed triples for the bare switchings |
| Theorem 1 | [Main](../lean/ComparableLadder/Main.lean) | `single_leaf_matching` | Classification for one added leaf |
| Theorem 1 | [Main](../lean/ComparableLadder/Main.lean) | `extension_classification` | Classification for arbitrary lists of labelled binary grafts |
| Corollary 2 | [Main](../lean/ComparableLadder/Main.lean) | `elongation_separates` | Separation from the mirrored family on stretching the path |
| Theorem 1 | [Tree](../lean/ComparableLadder/Tree.lean) | `Tree.triples_determine` | Recovery up to child swaps from inclusion of distinct-leaf triples |
| Lemma 3 | [Bottom](../lean/ComparableLadder/Bottom.lean) | `Net.reduces` | Existence of an ordinary or reticulated cherry |
| Lemma 3 | [Cherry](../lean/ComparableLadder/Cherry.lean) | `Net.ordinary_iff` | Ordinary cherry test |
| Lemma 4 | [Ladder](../lean/ComparableLadder/Ladder.lean) | `ladder_ascent` | Ascent along comparable near-siblings |
| Lemma 4 | [Ladder](../lean/ComparableLadder/Ladder.lean) | `ladder_reroute` | Rerouting the excluded root path |
| Lemma 4 | [Ladder](../lean/ComparableLadder/Ladder.lean) | `ladder_separation` | Transfer to the tree-path witness in condition W5 |
| Lemma 4 | [Ladder](../lean/ComparableLadder/Ladder.lean) | `parent_is_retic` | The candidate conditions force a reticulation parent |
| Lemma 5 | [Sides](../lean/ComparableLadder/Sides.lean) | `side_recovery` | Recovery from the local parent data |
| Lemma 5 | [Recognize](../lean/ComparableLadder/Recognize.lean) | `Net.recognized` | Recognition in the graph given the reticulation parent |
| Lemma 6 | [Genuine](../lean/ComparableLadder/Genuine.lean) | `Net.genuine` | A reticulated cherry meets all the candidate conditions |
| Theorem 7 | [Cherry](../lean/ComparableLadder/Cherry.lean) | `Net.oriented_iff` | Oriented reticulated cherry and exact visibility-set recognition |
| Lemma 8 | [Deletion](../lean/ComparableLadder/Deletion.lean) | `Net.peel_preserves` | Normality and preservation of triples and visibility on surviving vertices |
| Lemma 8 | [Deletion](../lean/ComparableLadder/Deletion.lean) | `Net.ordinary_deletion` | Ordinary cherry deletion away from the root |
| Lemma 8 | [Deletion](../lean/ComparableLadder/Deletion.lean) | `Net.oriented_deletion` | Reticulated cherry deletion and visibility of the attachment head |
| Lemma 9 | [Cherry](../lean/ComparableLadder/Cherry.lean) | `Net.unique_head` | Uniqueness of an eligible head with specified nonempty visibility |
| Theorem 10 | [Reconstruct](../lean/ComparableLadder/Reconstruct.lean) | `Net.reconstruction` | Label-preserving isomorphism from equality on distinct triples |
| Theorem 10 | [Complete](../lean/ComparableLadder/Complete.lean) | `Net.reconstruction_iff` | Injectivity and invariance under relabelling the internal vertices |
| Theorem 11 | [Screen](../lean/ComparableLadder/Screen.lean) | `Net.one_witness` | Recognition testing condition W4 on one representative |
| Theorem 11 | [Screen](../lean/ComparableLadder/Screen.lean) | `Net.selected_iff` | Visibility set from the displayed triples of the oriented pair |
| Lemma 12 | [Display](../lean/ComparableLadder/Display.lean) | `Net.display_terminal` | Boundary values by visibility and endpoint equality |
| Lemma 12 | [Display](../lean/ComparableLadder/Display.lean) | `Net.display_paired_step` | Recurrence for the later paired endpoint |
| Lemma 12 | [Display](../lean/ComparableLadder/Display.lean) | `Net.display_excluded_step` | Recurrence for the later excluded endpoint |

Use the [build and audit commands](../lean/README.md). The [Challenge](../lean/palomar/ComparableLadder/Challenge.lean) states the targets. The [Solution](../lean/palomar/ComparableLadder/Solution.lean) supplies their proofs. The [audit](../lean/scripts/Audit.lean) collects dependencies and checks the axiom set across the library and Solution. [Paper routes](paper_routes.tsv) record local citations. [Route differences](route_differences.tsv) explain direct uses of intermediate lemmas.
