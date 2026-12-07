# Lean coverage

The finite core uses the split coordinates and edge weights from the manuscript. The definition of distance is the least weight of any undirected walk between the designated terminals.

| Claim | Lean declaration |
| --- | --- |
| The split incompatibility graph is connected and the incidence graph has a nonincident pair | `incompatibility_component` |
| The exhibited minimum partition is admissible and is obtained by the stated clockwise scan | `minimum_greedy_partition` |
| The boundary weights are endpoint sums and the inside tree realizes the split metric restricted to the partition | `source_construction` |
| The straight-line drawings respect the outer cycles and have the indicated Euler counts | `planar_face_counts` |
| The terminals follow the prescribed order on each outer cycle | `terminals_in_order` |
| Both networks realize the original split metric | `realize_same_metric` |
| Removing any output edge increases at least one original terminal distance | `no_edge_pruning` disallows the original distance for a witnessed pair |

The minimum-partition proof forces a cut in each of the disjoint open arcs between nonincident endpoints. The geometry proof verifies rational orientation certificates. Feasible vertex potentials bound the weight of every walk from below. Explicit walks attain these bounds in the distance calculation, and potentials for each edge deletion certify a strict increase for a fixed terminal pair.

The manuscript interprets the finite certificates as a run of Phipps and Bereg’s A2, applies the plane Euler formula, adds pendants for literal leaf labels, and proves the unbounded family by vertex sums. These deductions are at manuscript scope. The native Java release’s partition choices are untested.
