# Correspondence between the paper and Lean

The [manuscript](paper.tex) uses graph isomorphisms preserving taxa and split colours. The [interface](../lean/palomar/SplitHexagon/Challenge.lean) and [proofs](../lean/palomar/SplitHexagon/Solution.lean) export the following statements. The [audit](../lean/scripts/Audit.lean) maps each statement to its proof declaration and checks the dependencies in [the reference list](paper_routes.tsv).

| Paper | Formal scope |
| --- | --- |
| `lem:criteria` | [Criteria](../lean/SplitHexagon/Criteria.lean) derives the frontier equivalence and total-edge lower bound for outer-labelled drawings from NANUQ Proposition 30 and the Dress and Huson colour-class bound. The latter bound holds without the outer-label restriction in the underlying library. |
| `lem:octagon` | [Main](../lean/SplitHexagon/Main.lean) verifies colours, cuts, alternating faces, chords and proper crossing tests. [Descent](../lean/SplitHexagon/Descent.lean) checks that the missing link from index 1 to 4 violates the one-bit condition on the bare octagon. |
| `lem:patch` | [Patches](../lean/SplitHexagon/Patches.lean) defines the optional faces. [Dart](../lean/SplitHexagon/Dart.lean) verifies the supporting lines and projections, positions, empty parallelograms, boundary incidence and edge colours. Each distinct pair admits a step decreasing the Hamming distance. |
| `thm:strict` | [Geodesic](../lean/SplitHexagon/Geodesic.lean) proves the minimum length of walks with the given edges. The lower bound uses a unit change per edge. |
| `lem:hex` | [Defs](../lean/SplitHexagon/Defs.lean) and [Main](../lean/SplitHexagon/Main.lean) check the split codes, cuts, counts, faces, proper crossing tests and possible centres. |
| `lem:local` | [Descent](../lean/SplitHexagon/Descent.lean) checks distance reduction, the unit bound, unique codes and the mode test. |
| `thm:glue` | [Space](../lean/SplitHexagon/Space.lean) encodes vertices by words with at most one nonzero block. [Bouquet](../lean/SplitHexagon/Bouquet.lean) proves the minimum walk length by induction on the distance sum. |
| `thm:count` | [Bouquet](../lean/SplitHexagon/Bouquet.lean) recovers the modes from the set of allowed words, sums the edge costs and counts all modes and the fully filled modes. |

Lean treats the finite certificates as explicit arithmetic and graph statements. The paper uses the Jordan separation and Euler arguments to interpret the coordinates and counts as plane drawings, places repeated blocks in disjoint sectors, and identifies different sets of codes with distinct labelled graphs. The formal minimum bounds take a plane drawing as input. The conversion from the tables to the library's topological drawing type lies outside the proof. The [independent checks](../checks/strict.py) traverse the faces of the coordinate drawings and compute graph distances by breadth-first search.
