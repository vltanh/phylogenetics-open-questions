# Lean scope

`ordered_fillers_dense`, `reduction_is_dense`, and `two_cell_reduction_is_dense` show that both actual input constructions list a quartet for every four-set. The proof sorts the four labels by their injective order rank. `bridge_crossing_paths_meet` uses reachability after deleting one edge to prove that two paths crossing its cut share an endpoint of that edge. Edge identities make the crossing lemma valid for parallel edges as well. The manuscript's witnesses satisfy the original graph convention.

The anchor table certificates work on the three arm lists using the cyclic noncrossing and three-arm rule of Lemma 2. Lean proves that every three-arm placement occurs in the permutation and split enumeration and that exactly the listed orientations pass the table. It verifies that each anchor four-set has two listed resolutions. The independent Python checks compare the same table against actual vertex-disjoint paths.

The manuscript proves the full theta display rule, the bridge-tree and blob arguments, the general two-resolution bound, the 3-colorability equivalence, and the linear witness size. The complexity class consequences and the fixed-parameter lower bound follow in the manuscript.

From `lean`, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](../lean/palomar/DenseLevelTwo/comparator.json) specifies the checked interfaces.
