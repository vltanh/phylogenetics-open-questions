# Source and verification scope

Van Iersel, Moulton and Murakami define simple unit-edge binary networks and permit a leafless side of a cut edge in Definition 2.1, pp. 4–5. Their discussion on pp. 28–29 asks to realize the matrix entries as selected path lengths. Shortest distances from a binary level-one network give a promised case through Theorem 4.2. The weighted result of Chang et al. uses shortest distances from an ultrametric one-articulated network and minimizes hybrid nodes. [Van Iersel et al.](https://doi.org/10.1016/j.aam.2020.102075) · [Chang et al.](https://doi.org/10.1089/cmb.2017.0148)

The Lean demands are positive off the diagonal and have at least two taxa. A path is an injection from its positions into the vertices, with the input endpoints and consecutive edges. `Admissible` describes the quotient of the path positions, with every vertex used by a label or path and exactly the union of consecutive path edges. The graph connectivity predicate uses undirected reachability.

| Manuscript scope | Lean declaration |
| --- | --- |
| Theorem 1, connected core with internal degrees two or three | `admissible_core_structure` |
| Theorem 1, extending an admissible core with the explicit size bound | `bounded_of_admissible` |
| Theorem 1, finite path-position characterization | `partition_iff` |
| Theorem 1, bounded realization for realizable data | `bounded_realization` |

The executable also handles a singleton and rejects zero off-diagonal entries. Its fixtures check actual selected paths against generated binary graphs, exact short-distance support constraints, Kraft rows, uniform large distances and the special small cases. The manuscript establishes the enumeration procedure, its complexity statements, the Kraft criterion, the code-based construction and the three-taxon classification.
