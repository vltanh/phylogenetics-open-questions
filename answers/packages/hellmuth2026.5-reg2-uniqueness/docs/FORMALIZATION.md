# Formalization guide

The [numbered results](paper.tex) map to [proof declarations](theorem-map.tsv) and [comparison targets](../checks/target-map.json). The [Challenge](../lean/palomar/Regularization/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/Regularization/Solution.lean) applies proofs from the library. See [local verification](../SUBMISSION.md).

## Finite DAGs and LCA data

[ReachDefs](../lean/Regularization/ReachDefs.lean) represents a finite DAG by its reachability order. A smaller vertex is a descendant. The labelled tips are injective, each is minimal and every vertex lies above at least one tip. The source assumes a nonempty label set. The order statements also work for the empty order. A singleton or doubleton is indexed by `Locus`. The full relation uses the least common ancestors of these sets. The sparse relation restricts the full relation to doubletons whose intersection has size one.

[Readout](../lean/Regularization/Readout.lean) proves that a unique minimal common ancestor in a finite DAG is least. It equates successful table lookups with the corresponding LCA clusters, proves closure and reads out the exact sparse relation. [Realization](../lean/Regularization/Realization.lean) constructs a finite order with a vertex for each member of the cluster family and incomparable copies for every unsupported pair. Its only strict comparisons are strict inclusions of vertex masks. The proof checks both which LCAs exist and what their descendant sets are.

[Equivalence](../lean/Regularization/Equivalence.lean) proves that two retained orders are isomorphic fixing the labels exactly when their cluster families agree. The cluster map is an order isomorphism on the retained vertices. This file also proves that equality of the full non-strict relations is equivalent to equality of the tables. The two equivalences have different right sides.

## Least table and deviations

[Model](../lean/Regularization/Model.lean) uses doubletons represented by finsets of cardinality two. A table entry is absent or contains the leaf mask of its defining pair. The sparse relation includes every ordered comparison between defined pairs sharing exactly one leaf whose source pair is contained in the target mask. `CloseWith` intersects all obeying supersets of a seed. `leastTable` closes the observed seeds and leaves all other pairs unsupported.

[Verified](../lean/Regularization/Verified.lean) proves forcedness of the least table. `support_possible` gives an exact test for defining an absent pair in some realization. `jointly_possible` combines feasible support additions and `support_families` separates their families. `membership_possible` tests a leaf in one forced row. Closing with a single new rule makes every changed row contain its conclusion, so the original enlarged cluster disappears. `least_table_uniqueness` and `no_change_forces_table` distinguish equality of the whole family from equality of table entries.

[Criterion](../lean/Regularization/Criterion.lean) transports the table results to DAGs. `exact_consistency` decides existence by testing the least table. `support_spectrum` characterizes all possible supports. `regularization_criterion` quantifies over all finite DAGs with exactly the same sparse relation as the given DAG. `full_criterion` proves the same uniqueness test for all full comparisons. The common predicate `NoChange` forbids each feasible extra support and each fresh membership in a forced row.

## Verification boundary

The [audit](../lean/scripts/Audit.lean) checks project declarations and exports cross-result dependencies. The [route check](../checks/check_routes.py) compares them with the numbered proof citations. The manuscript explains the translation between orders and graph arcs, deletion of irrelevant vertices, shortcut removal, optional rooting, the count from the possible supports and the complexity bounds. The [finite checks](../checks/verify.py) test the [executable algorithm](../code/regularization.py) and examples independently.
