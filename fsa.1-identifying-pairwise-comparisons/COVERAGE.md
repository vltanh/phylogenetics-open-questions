# Paper / Lean correspondence

All listed Lean proofs are **source-reviewed drafts; no compilation was performed**. Their concrete definitions and proof bodies are replayed in the independent Palomar Solution under namespace `PairCertificatesChallenge`. The library namespace is `PairCertificates`.

## Model correspondence

- A residue has a row and a natural-number position (`RowData`). Coordinates are injective. `Valid` requires labels to increase strictly along each row.
- `SameHomology` is equality of the two residue-equivalence relations. No theorem treats an arbitrary display order of incomparable columns as extra biological information.
- `Observes` contains the full equality iff for every residue pair in queried rows: nonmatches are included.
- `MatchPath` is an actual path through observed positive matches. `ColumnPath` is a nonempty path of actual within-row precedence steps. These definitions are not assumed black-box graph interfaces.
- `splitMap` and `mergeLabel` are the explicit numerical constructions in Theorem 1.
- `Incidence` gives one residue per support/row occurrence. Its numeric position is the column index; skipped positions do not affect order.
- `DesignQuery` is an actual finite set of rows. Lower bounds allow arbitrary extra query objects, making them stronger; `ProperQueries` restricts each member to cardinality two. The final proper-query budget theorem supplies valid two-row witnesses.
- `DesignRow` permits infinitely many unused connector names. Every residue instance and every query set is finite. The canonical witness uses exactly the finitely many named rows in the paper; unused names can only contribute useless extra queries to a lower bound.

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

The full **33-target** map is machine recorded in [formalization.yaml](lean/palomar/PairCertificates/formalization.yaml); [inventory.json](lean/palomar/PairCertificates/inventory.json) records all copied definitions and their source modules. Challenge contains all definitions and exactly these target statements. Solution contains all auxiliary lemmas and complete proof bodies. Neither imports the project library, the other environment, or a compiled theorem wrapper.

## Exact boundaries

The formal reduction is the all-budget equivalence, which is stronger than a single optimum equality. The paper's `OPT=5m−2+vc(G)` follows by taking a minimum cover and applying the lower bound; `canonical_optimal` also supplies the corresponding minimum-witness comparison. The generic existence of finite minima is standard and is not packaged as a separate new target.

Vertex Cover NP-completeness, machine encodings of polynomial reductions, finite topological sorting and explicit runtime/space bounds are ordinary background or paper-level arguments. They are **not** asserted as new Lean axioms. The `6m−2` number of possible column indices is in the formal construction; the `13m−4` residue count and `|V|+2m` named-row count are elementary counts in the paper and executable checks, without separate Lean cardinality declarations.

The observation-only implementation constructs and checks the finest positive quotient; its mathematical uniqueness specialization is formalized. The disjoint-set implementation, invalid-input rejection, topological ordering code and Python-to-Lean refinement are not formally verified. Greedy selection is an implementation utility with no approximation theorem.

Nothing in this package claims Lean kernel acceptance, a completed axiom audit, a Comparator/NanoDa run or a solution of noisy statistical pair selection.
