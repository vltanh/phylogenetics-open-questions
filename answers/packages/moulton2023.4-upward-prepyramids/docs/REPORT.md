# Proof and verification scope

Moulton and Wu's fourth question concerns ordinary upward planarity of an interval family under inclusion. Their Theorem 5.1 characterizes terminal planarity of regular networks and their Figure 8 separates terminal and upward planarity. Their convention starts at two taxa. The one-taxon Hasse graph is a trivial extension of the interval family definition. [Original question, Section 6](https://doi.org/10.1109/TCBB.2022.3185670)

| Lean declaration | Scope |
|---|---|
| `interval_subset_iff`, `same_endpoint_cover` | Endpoints characterize inclusion. The more recent interval sharing a right endpoint blocks an earlier interval from covering a later proper subinterval. |
| `five_has_obstruction`, `five_obstruction_arcs` | The concrete family omits the intermediate interval and contains every Hasse arc of the directed obstruction. |
| `six_contains_biclique`, `all_bicliques`, `balanced_biclique_budget` | The six-taxon family contains the stated biclique. The interval construction produces all stated parameters on the given taxon budget. |

The manuscript uses the st-subdivision and nonplanarity of its augmentation, the drawing sequence certificate, and the rotation system criterion. It also derives treewidth and pathwidth bounds from the verified interval graph constructions. The checker rebuilds the Hasse arcs, checks every smaller boundary, and replays the drawing and rotation certificates. [Source for the separate repeated-cluster construction, Figure 6](https://pmc.ncbi.nlm.nih.gov/articles/PMC10564800/)
