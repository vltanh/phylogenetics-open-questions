# Formalization map

Each numbered proof in the [paper](paper.pdf) has a label in the [statement table](theorem-map.tsv). The [reference table](paper_routes.tsv) records which numbered results its proof uses. The [route check](../checks/check_routes.py) compares these references to the Lean audit.

## Meaning of the inputs

[Network](../lean/OneComponentNormal/GraphDefs.lean) uses a finite multiset of distinct active vertex names in an arbitrary type. A row lists the ordinary children, reticulation children and the taxon of an ordinary leaf. Each reticulation has a fixed outgoing edge to the leaf with its own name. The stem points to the distinguished active root. A rank decreasing along active arcs certifies acyclicity. The isomorphism test preserves active incidences and labels and ignores the rank. Mapping a repetition-free multiset onto another by equality with multiplicity forces a bijection on active vertices.

[Core](../lean/OneComponentNormal/Defs.lean) and the [finite counting definitions](../lean/OneComponentNormal/CountingDefs.lean) give the independent object sets. The role alphabets of a general profile may overlap. A completed network uses complementary sets of ordinary and reticulation taxa. The [table program](../lean/OneComponentNormal/TableDefs.lean) stores earlier ordinary counts and tabulates factorials. The theorem `tabulated_correct` equates its output with the cardinality of the isomorphism quotient, for an arbitrary finite set of natural-number taxon labels.

## Correspondence

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `lem:normal` | `normal_iff_no_comparable_equal_marks` | [Ancestry](../lean/OneComponentNormal/Ancestry.lean) | Normality excludes all comparable equal marks. |
| `lem:canonical` | `canonical_iso_iff_eq` | [Basic](../lean/OneComponentNormal/Basic.lean) | Canonical isomorphic terms are equal. |
| `lem:canonical` | `unique_canonical_representative` | [Normalization](../lean/OneComponentNormal/Normalization.lean) | Distinct ordinary labels give a unique representative. |
| `lem:objects` | `mem_objects_iff` | [Basic](../lean/OneComponentNormal/Basic.lean) | The bounded object set has exactly the requested profile. |
| `lem:objects` | `mem_profileObjects_iff` | [Recurrence](../lean/OneComponentNormal/Recurrence.lean) | Arbitrary finite mark multiplicities have the same exhaustive specification. |
| `lem:read` | `exists_read` | [GraphRead](../lean/OneComponentNormal/GraphRead.lean) | Every adjacency table admits a reading by core terms. |
| `lem:read` | `canonical_read` | [GraphPaths](../lean/OneComponentNormal/GraphPaths.lean) | Canonical readings exist on every network. |
| `lem:structure` | `graph_structure` | [GraphFacts](../lean/OneComponentNormal/GraphFacts.lean) | Each vertex is reachable and the order follows from the leaf count. |
| `lem:paths` | `normal_read_iff` | [GraphPaths](../lean/OneComponentNormal/GraphPaths.lean) | Strict parent reachability is equivalent to the forbidden mark pattern. |
| `lem:iso` | `iso_iff_root` | [GraphIso](../lean/OneComponentNormal/GraphIso.lean) | Rooted network isomorphism is equality of canonical root terms. |
| `lem:iso` | `iso_labels` | [GraphFacts](../lean/OneComponentNormal/GraphFacts.lean) | Network isomorphisms preserve the set of reticulation taxa. |
| `lem:fold` | `folding_iff` | [GraphCount](../lean/OneComponentNormal/GraphCount.lean) | A counted term is precisely a canonical reading of a normal network. |
| `thm:graphs` | `graph_equiv` | [GraphCount](../lean/OneComponentNormal/GraphCount.lean) | Network isomorphism classes correspond bijectively to counted cores. |
| `thm:graphs` | `graph_count` | [GraphCount](../lean/OneComponentNormal/GraphCount.lean) | The graph quotient and the finite specification have the same cardinality. |
| `lem:one` | `exists_chain_of_one_leaf` | [Extremal](../lean/OneComponentNormal/Extremal.lean) | A single ordinary leaf forces a chain. |
| `lem:one` | `two_leaves_le_of_reticulation` | [Extremal](../lean/OneComponentNormal/Extremal.lean) | A reticulated normal network needs at least two ordinary leaves. |
| `thm:classification` | `matches_two_leaves_iff` | [Extremal](../lean/OneComponentNormal/Extremal.lean) | The ordered chains run through all pairs of permutations. |
| `thm:classification` | `matches_two_leaves_unique` | [Extremal](../lean/OneComponentNormal/Extremal.lean) | Two ordinary leaves determine a unique pair of permutation chains. |
| `cor:count` | `count_two_leaves` | [Extremal](../lean/OneComponentNormal/Extremal.lean) | Fixed ordinary labels give a squared factorial. |
| `cor:count` | `extremal_count_formula` | [Extremal](../lean/OneComponentNormal/Extremal.lean) | An ordinary pair contributes the binomial factor. |
| `cor:count` | `graph_extreme` | [GraphCount](../lean/OneComponentNormal/GraphCount.lean) | Complementation identifies the extremal count with the graph quotient. |
| `thm:labelled` | `profileCount_recurrence` | [Recurrence](../lean/OneComponentNormal/Recurrence.lean) | Decomposition at the root counts every distinct submultiset once. |
| `thm:compression` | `profileCount_relabel` | [Relabel](../lean/OneComponentNormal/Relabel.lean) | Independent label permutations preserve profile counts. |
| `thm:compression` | `count_eq_scalarCount` | [Relabel](../lean/OneComponentNormal/Relabel.lean) | The role counts determine every disjoint profile count. |
| `thm:compression` | `networkCount_eq_choose_mul` | [Relabel](../lean/OneComponentNormal/Relabel.lean) | Each choice of reticulation taxa gives the same count. |
| `lem:codes` | `card_leafSplits_fiber` | [SplitCount](../lean/OneComponentNormal/SplitCount.lean) | The least ordinary leaf fixes the side of the split. |
| `lem:codes` | `decode_encodeMarks` | [MarkSplit](../lean/OneComponentNormal/MarkSplit.lean) | Multiplicities recover the locations of all endpoint labels. |
| `lem:codes` | `encode_decodeMarks` | [MarkSplit](../lean/OneComponentNormal/MarkSplit.lean) | Every mark submultiset is recovered from its locations. |
| `lem:codes` | `sum_markCodes_apply_card` | [MarkSplit](../lean/OneComponentNormal/MarkSplit.lean) | Subset sizes supply the mark binomial coefficients. |
| `thm:scalar` | `scalarCount_recurrence` | [Scalar](../lean/OneComponentNormal/Scalar.lean) | The scalar recurrence holds for every nonnegative profile. |
| `thm:evaluator` | `countDP_eq_profileCount` | [Recurrence](../lean/OneComponentNormal/Recurrence.lean) | The labelled recursion is exact at sufficient fuel. |
| `thm:evaluator` | `exactCount_eq_count` | [Recurrence](../lean/OneComponentNormal/Recurrence.lean) | The completed labelled count requires no core enumeration. |
| `thm:evaluator` | `networkCountDP_correct` | [Recurrence](../lean/OneComponentNormal/Recurrence.lean) | Complementary role assignments give the all-taxon evaluator. |
| `thm:evaluator` | `scalarDP_eq_scalarCount` | [ScalarDP](../lean/OneComponentNormal/ScalarDP.lean) | The scalar recursion is exact at sufficient fuel. |
| `thm:evaluator` | `scalarNetworkCount_correct` | [ScalarDP](../lean/OneComponentNormal/ScalarDP.lean) | Fuel twice the taxon count suffices for the scalar algorithm. |
| `thm:pending` | `single_factor` | [Insert](../lean/OneComponentNormal/Insert.lean) | Pending singles contribute a rising factorial. |
| `thm:paired` | `paired_recurrence` | [Table](../lean/OneComponentNormal/Table.lean) | The paired recurrence only visits smaller ordinary counts. |
| `thm:table` | `table_correct` | [Table](../lean/OneComponentNormal/Table.lean) | Every cell of the bottom-up array equals the independent specification. |
| `thm:table` | `tabulated_correct` | [Table](../lean/OneComponentNormal/Table.lean) | The program counts graph isomorphism classes on any finite taxon set. |
| `cor:summands` | `table_summands` | [TableBounds](../lean/OneComponentNormal/TableBounds.lean) | The full rectangle has an exact number of innermost summands. |
| `lem:chains` | `single_leaf` | [Boundary](../lean/OneComponentNormal/Boundary.lean) | A one-leaf core orders its singles and has no pair. |
| `lem:chains` | `two_with_singles` | [Boundary](../lean/OneComponentNormal/Boundary.lean) | A pending-label factor extends the extremal count. |
| `thm:adjacent` | `three_ordinary` | [Boundary](../lean/OneComponentNormal/Boundary.lean) | A single sum counts the three-ordinary-leaf profiles. |
| `thm:adjacent` | `graph_near_extreme` | [Boundary](../lean/OneComponentNormal/Boundary.lean) | The adjacent reticulation row follows by choosing the ordinary triple. |
| `cor:feasible` | `graph_positive` | [TableBounds](../lean/OneComponentNormal/TableBounds.lean) | The graph count is positive exactly at the feasible taxon and reticulation counts. |
