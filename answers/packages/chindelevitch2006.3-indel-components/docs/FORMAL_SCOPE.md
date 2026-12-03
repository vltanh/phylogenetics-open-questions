# Formal scope

| Paper | Lean target |
| --- | --- |
| Theorem 1 and its edge-category consequence | trim_alignment, hull_constraints, edge_category |
| Proposition 2 | cut_identity |
| Corollary 3 | separability_and_budget |
| Theorem 4 | frontier_dominance, frontier_size, edge_transition |
| Proposition 5 | split_edge |
| Proposition 6 | binary_obstruction |
| Proposition 7 | compress_run |

The shared definitions encode the rooted tree, observed leaf states, weak and trimmed column feasibility, and a directional flag scan charging an opening and base lengths as in the paper. The draft represents the mixed-difference test as an equation on the four discounts. The dynamic-programming statements cover retention of optimal representatives, their count, and the edge-local transition charges. Tree postorder implementation, the arithmetic operation count and the dependency-graph comparison are argued in the paper. The expanded-run cost is expressed as the single-copy cost and its extra linear charges.

All eleven theorem proofs are placeholders. Lean elaboration, kernel verification and Comparator were deferred. The exact finite checks run separately with Python.
