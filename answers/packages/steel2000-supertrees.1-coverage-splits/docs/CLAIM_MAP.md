# Formal scope

| Manuscript claim | Lean declaration |
| --- | --- |
| Theorem 1, output has exactly the selected cuts and the union of input labels. Its cuts are nontrivial, complementary, and pairwise compatible. | `CoverageSplits.supertree_valid` |
| Theorem 1, source-order invariance | `CoverageSplits.source_order_invariant` |
| Theorem 1, taxon-renaming equivariance | `CoverageSplits.taxon_equivariant` |
| Theorem 1, strict consensus on complete coverage | `CoverageSplits.strict_consensus_on_common_leaves` |
| Proposition 1, exact leaf and cut counts on incomplete profiles with a rooted caterpillar on the shared leaf set | `CoverageSplits.large_patchy_family` |

The cut representation stores both orientations of every nontrivial split. The manuscript gives the graph realization and uniqueness argument, the deterministic time and space bounds, and the incomplete family with any fixed binary rooted tree on the shared leaves. The family declaration specializes the shared tree to a rooted caterpillar.
