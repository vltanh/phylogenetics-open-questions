# Paper and Lean correspondence

The library uses `PairCertificates`. The independent Challenge and standalone Solution use `PairCertificatesChallenge`.

## Model correspondence

- A residue has a row and a natural-number position (`RowData`). Coordinates are injective. `Valid` requires labels to increase strictly along each row.
- `SameHomology` is equality of the two residue-equivalence relations. No theorem treats an arbitrary display order of incomparable columns as extra biological information.
- `Observes` contains the full equality iff for every residue pair in queried rows. Nonmatches are included.
- `MatchPath` is an actual path through observed positive matches. `ColumnPath` is a nonempty path of actual within-row precedence steps. These definitions are not assumed black-box graph interfaces.
- `splitMap` and `mergeLabel` are the explicit numerical constructions in Theorem 1.
- `Incidence` gives one residue per support/row occurrence. Its numeric position is the column index. Skipped positions do not affect order.
- `DesignQuery` is an actual finite set of rows. Lower bounds allow arbitrary extra query objects, making them stronger. `ProperQueries` restricts each member to cardinality two. The final proper-query budget theorem supplies valid two-row witnesses.
- `DesignRow` permits infinitely many unused connector names. Every residue instance and every query set is finite. The canonical witness uses exactly the finitely many named rows in the paper. Unused names can only contribute useless extra queries to a lower bound.

## Central statements

| Paper | Library module | Declarations |
|---|---|---|
| Theorem 1, split witness | `Split.lean` | `split_valid`, `split_observes`, `split_separates`, `necessary_connected` |
| Theorem 1, merge witness | `Merge.lean` | `mergeLabel_eq_iff`, `merge_valid`, `merge_observes`, `merge_collapses`, `necessary_separation` |
| Theorem 1, converse | `Paths.lean` | `connected_preserves_columns`, `columnPath_preserved`, `sufficient_certificate` |
| Theorem 1, exact iff | `Merge.lean` | `identification_iff` |
| Corollary 2 | `Merge.lean` | `chain_identification_iff` |
| Section 3, positive-component uniqueness criterion | `Merge.lean` | `positive_quotient_identification_iff` |
| Lemma 3, genuine ordered incidence alignment | `Incidence.lean` | `incidence_valid`, `incidence_connected_iff`, `adjacent_supports_chain`, `incidence_chain_identification_iff` |
| Lemma 3, guards and exact count | `Guards.lean`, `Cost.lean` | `expanded_adjacent`, `expanded_connected_iff`, `guarded_identification_iff`, `card_guardQueries` |
| Theorem 4, pair and triangle requirements | `Incidence.lean`, `Guards.lean` | `pair_connected_iff`, `triple_connected_iff`, `base_connected_iff`, `triangle_connected_iff` |
| Theorem 4, arbitrary-query lower bound | `Cost.lean` | `projection_is_cover`, `canonical_projection_subset`, `query_card_lower`, `design_budget_iff` |
| Theorem 4, actual alignment-to-design equivalence | `Reduction.lean` | `graph_identification_iff` |
| Theorem 4, exact all-budget reduction | `Reduction.lean` | `identification_budget_iff`, `proper_identification_budget_iff` |
| Theorem 4, explicit attaining witness | `Cost.lean`, `Reduction.lean` | `canonical_optimal`, `graph_canonical_identifies`, `graph_canonical_card`, `graph_canonical_proper` |
| Theorem 4, column occupancy | `Reduction.lean` | `graph_columns_small` |

[Metadata](lean/palomar/PairCertificates/formalization.yaml) maps the statements to the paper. The [inventory](lean/palomar/PairCertificates/inventory.json) links copied definitions to source modules. Both comparison environments import only Mathlib.

Lean characterizes identification up to homology for exact match and nonmatch observations, constructs ambiguity witnesses, and proves the budget equivalence for unordered pairs on the guarded alignment. The paper uses polynomial encoding, topological sorting and classical Vertex Cover hardness to establish NP-completeness of the decision problem and NP-hardness of optimization.

The construction uses `6m−2` possible column indices. The paper and executable checks derive the residue count `13m−4`. The observation-only theorem assumes a valid, positively connected alignment. The program constructs the positive quotient, checks validity and orders it topologically. The program and its rejection of invalid input are tested separately.
