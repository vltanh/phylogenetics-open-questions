# Proof map

The [paper](paper.pdf) uses condition (T1) of [Ebert, Lindeberg and Hellmuth](https://arxiv.org/abs/2606.24415). The library namespace is `LevelOneTriples`. The independently stated targets use `LevelOneTriplesChallenge`.

## Definitions

`Defs` specifies networks by finite vertex and arc sets, with taxon vertices exactly the leaves. `Rooted` requires a root reaching every vertex, acyclicity and the phylogenetic degree condition. It allows a reticulation at a leaf. `Lca` is a common ancestor reachable from every common ancestor. In a finite DAG this is equivalent to uniqueness of the lowest common ancestor. `Displays` requires distinct leaves, a unique LCA on each pair and a strict descendant comparison with the common cross LCA. The close pair is stored in order but its order has no effect on display. A missing LCA prevents display.

`LevelOne` uses simple undirected cycles, distinguished by edge sets including both orientations. `WitnessDefs` gives the priority rule for caterpillars. `SplitDefs` specifies the reduced constraint set, Boolean encoding and split property. `Valid` uses zero-based variable indices, positive variable count and three distinct indices per clause. The Python front end uses one-based indices.

`KDefs` names the markers and the tests of `KForces`. `KLevelDefs` gives their explicit finite triple sets, together with `LevelAtMost`. For each simple cycle the latter requires a set covering all convergence vertices of cycles connected to it by a chain of overlaps of at least two vertices. The total indegree excess over that set is bounded by the level. The paper proves the connection with the usual block rank, including at cut vertices.

## Correspondence

| Paper | Formal statements and proof |
| --- | --- |
| Equation (1) and Boolean tests in `thm:hard` | `encode_equivalence` checks the complement and constraint transformation. `ordered_forbiddens` verifies all Boolean exclusions in a priority-ordered witness. `decode_forbiddens` recovers an assignment from a split with the same-color pair property. |
| `lem:cactus` | `Order`, `Links`, `Fan` and `Cone` construct paths through distinct children and compare the cycles they form. `cactus_lca` gives the LCA for every vertex pair. `one_reticulation_level_one` in `Unicycle` proves the cycle condition for semi-binary networks with one reticulation. |
| `lem:anchor` | `anchor_color` derives `SplitColor` using the path lemmas and unique child assignments in `Anchor`. It uses only the exclusions of this lemma. |
| `thm:hard` | `network_witness` realizes the ordered caterpillars on a binary normal network with exactly one reticulation. The modules imported by `Witness` construct the arcs, verify degrees, prove reachability and compute the required LCA comparisons. `cactus_reverse` recovers satisfiability under the reduced exclusions. `reduced_cactus_correct` and `reduced_normal_correct` give the resulting equivalences. `level_one_reduction_correct` and `normal_one_reticulation_reduction_correct` cover the version with the additional exclusions in the proof. Binary level one lies between the witness and reverse classes. |
| `lem:packed` | `global_level` bounds the level by total indegree excess. `KPeak` constructs cycles with prescribed paths, `KSupports` locates marker LCAs, and `KPack` proves `forcing_lower` and the saturation of the bound. `KLocked` identifies the incoming arcs of the convergence vertices. `k_color` in `KColor` proves the split with the required pair LCAs. The formal lower bound takes all `KForces` tests. Its proof uses only `lanes` and `links` from (2). |
| `thm:fixed` | `k_witness` in `KWitness` constructs the binary normal graph with global excess at most k. `KReductions` translates finite sets to marker conditions and proves `fixed_level_reverse`. `fixed_level_normal` and `fixed_level_correct` in `KMain` give the equivalences for exact-level binary normal witnesses of bounded total excess and all rooted networks at level at most k. The lower bound forces equality for the level and for the total excess of those normal witnesses. |
| `thm:degree` | `tree_color` forces the partition at a degree-bounded root. `tree_witness` supplies the caterpillars and any required extra root branches. `bounded_tree_reduction_correct` is the equivalence for every bound at least two. |

## Scope and replay

The formal conclusions are reductions preserving satisfiability. The complexity-theoretic facts about positive NAE-3-SAT, bounds on reduction cost and certificate size, graph interpretation by blocks, and the cited unrestricted-degree algorithm are outside Lean. The Python tests provide finite examples.

From the package root run `python3 checks/sync_palomar.py --check`. This compares the statement signatures, Solution wrappers, comparator configuration and audit imports to the library. Run `lake build` and `lake env lean scripts/Audit.lean` under `lean/`. The audit imports every library module and the Solution and checks the transitive axioms of their declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The independent Challenge is the sole source of placeholder proofs. Its imports contain only definitions and Mathlib. The Comparator configuration is `lean/palomar/LevelOneTriples/comparator.json`.
