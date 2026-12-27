# Paper and Lean correspondence

Implementation declarations are in `ResistanceKalmanson`. The independent Challenge and matching Solution export the theorem statements in `ResistanceKalmansonChallenge`. `lean/scripts/sync_challenge_defs.py --check` verifies the shared definitions and statement text.

| Paper result | Lean declaration(s) | Proof correspondence |
| --- | --- | --- |
| Theorem 1: uniform criterion, quartet and prescribed order | `uniform_quartet_iff`, `uniform_order_iff`, `linkage_iff_crossingForest` | Zero crossing forest mass gives both inequalities; a crossing forest gives the explicit violating assignment. The third condition is obtained by the proved linkage–forest equivalence. |
| Proposition 2: two exact slack identities and fixed-weight criterion | `resistance_slack`, `resistance_slack_second`, `fixed_weight_criterion` | `forest_slack` and `forest_slack_second` use the two-component quotient to color the vertices and check all sixteen Boolean assignments. Finite sums and positive tree mass give the result. |
| Lemma 3: connected completion | `extend_connected_pair` | A finite maximum of the union cardinality of disjoint connected supersets. An exit edge adds a new vertex to one part and contradicts maximality. |
| Lemma 4: linkage–forest equivalence | `linkage_iff_crossingForest` | `linkage_iff_crossingCut` proves extension of disjoint walks to a connected cut. `crossingCut_iff_forest` applies the Mathlib spanning-forest theorem and identifies components with `Bool`. |
| Theorem 5: explicit simultaneous violation | `crossing_forest_witness` | Equal forest edge counts force each different forest to use an outside edge. Its monomial is at most epsilon; the selected monomial is 1. Both noncrossing masses are less than 1. |
| Corollary 6: finite test family and size | `finite_test_family`, `twoForests_card_le` | Failure produces a crossing forest whose designated assignment belongs to the test family. Injecting forest edge sets into the edge powerset gives the size bound. |
| Proposition 7: pendant invariance | `pendant_invariance` | All three quartet pairing sums gain the same additive pendant contribution. |

## Exact conventions

`twoForests G` is a finite set of actual simple spanning subgraphs `F ≤ G`, with `F.IsAcyclic` and exactly two connected components. The components are unordered, and each edge set is counted once.

`HasLinkage G a c b d` uses two walks with disjoint vertex supports. Loop erasure turns these into disjoint simple paths, so the property is equivalent to the paper's path definition. Conversely, simple paths are walks. The implementation proves completion directly for the walk supports.

`pairing F a b c d` means that `a,b` are connected, `c,d` are connected, and `a,c` are disconnected. Under the two-component condition this is precisely the pairing `ab | cd`. Other terminals may lie in either component.

`resistance` is the Kirchhoff weighted spanning-two-forest quotient. The weighted matrix-tree identity gives its electrical interpretation.

The paper uses a distinct terminal sequence. The Lean statements in fact allow any map `Fin n → V`; the paper's statements are the injective special case. The quartet inequalities are indexed by increasing positions in the terminal map.

## Explicit external boundaries

- The classical electrical interpretation of the Kirchhoff forest quotient comes from the weighted matrix-tree theorem.
- The manuscript derives the recognition bound from Shiloach's established algorithm.
- The series law identifying newly attached leaves with additive pendant terms is standard circuit background. The cancellation statement itself is formalized.
- The independent Python program checks the illustrative `K4` voltage calculation.
