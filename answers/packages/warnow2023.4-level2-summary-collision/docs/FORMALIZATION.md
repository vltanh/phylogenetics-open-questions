# Proof map

Lean proves the graph witnesses, grafting, threshold under simple suppression, character support transfer and separation, conditional single-gain equality, fixed-parameter determinant and binary mixture theorem. The latter uses independent gain trials within a class and continuity of matrix inversion. Exact finite enumeration and the example of recovering mixing weights by subset inversion are executable checks.

[Defs](../lean/LevelTwoWern/Defs.lean) gives the genetic and contact arcs, history choices and observation rules. [Scaffold](../lean/LevelTwoWern/Scaffold.lean) defines simple suppression. [Frame](../lean/LevelTwoWern/Frame.lean) records the six-leaf adjacency template. [SupportDefs](../lean/LevelTwoWern/SupportDefs.lean) allows missing states. [FactorDefs](../lean/LevelTwoWern/FactorDefs.lean) gives the history weights and path products.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `graft_simple` | [Collision](../lean/LevelTwoWern/Collision.lean) | Theorem 1, graph and clade witnesses |
| `seven_port_collision` | [Collision](../lean/LevelTwoWern/Collision.lean) | Theorem 1, graph and clade witnesses |
| `grafted_collision` | [Collision](../lean/LevelTwoWern/Collision.lean) | Theorem 1, graph and clade witnesses |
| `conditional_one_gain_collision` | [Collision](../lean/LevelTwoWern/Collision.lean) | Theorem 5, joint single-gain law |
| `irreversible_separation` | [Factor](../lean/LevelTwoWern/Factor.lean) | Theorem 6, irreversible binary changes |
| `level_two_needs_six` | [Lower](../lean/LevelTwoWern/Lower.lean) | Lemma 2, girth bound |
| `six_leaf_shape` | [Main](../lean/LevelTwoWern/Main.lean) | Lemma 2, equality case |
| `transfer_support` | [Main](../lean/LevelTwoWern/Main.lean) | Theorem 4, genetic split transfer |
| `suppression_counterexample` | [Parallel](../lean/LevelTwoWern/Parallel.lean) | Section 3, simplicity of root suppression |
| `six_observations` | [Patterns](../lean/LevelTwoWern/Patterns.lean) | Theorem 4, paired observations |
| `three_states_separate` | [Patterns](../lean/LevelTwoWern/Patterns.lean) | Theorem 4, paired observations |
| `paired_observations` | [Patterns](../lean/LevelTwoWern/Patterns.lean) | Theorem 4, paired observations |
| `six_leaf_containment` | [Sharp](../lean/LevelTwoWern/Sharp.lean) | Theorem 3, recovery on six leaves |
| `six_leaf_quartets_determine_unrooted_graph` | [Sharp](../lean/LevelTwoWern/Sharp.lean) | Theorem 3, recovery on six leaves |
| `two_support` | [Support](../lean/LevelTwoWern/Support.lean) | Theorem 4, lower bound for observed leaves |
| `small_support` | [Support](../lean/LevelTwoWern/Support.lean) | Theorem 4, lower bound for observed leaves |
| `terminal_pattern` | [Pooling](../lean/LevelTwoWern/Pooling.lean) | Lemma 7, terminal templates |
| `positive_channel` | [Pooling](../lean/LevelTwoWern/Pooling.lean) | Lemma 8, strict positivity and unit sums |
| `channel_inverse` | [Pooling](../lean/LevelTwoWern/Pooling.lean) | Lemma 9, inversion through the identity |
| `pooled_binary` | [Pooling](../lean/LevelTwoWern/Pooling.lean) | Theorem 10, arbitrary positive pooled binary law |
| `ambiguity_threshold` | [Threshold](../lean/LevelTwoWern/Threshold.lean) | Theorem 3, one-sided ambiguity threshold |

## Observation laws

The graph theorem fixes the leaf labels. Simple suppression rules out a contact between children of the root. The six-leaf argument uses the theta graph forced by the girth condition. The [four-leaf example](../lean/LevelTwoWern/Parallel.lean) shows why suppressing parallel edges into one edge would invalidate the size bound.

The [mixture definitions](../lean/LevelTwoWern/PoolingDefs.lean) use one template for each binary leaf pattern. Edge trials are independent within the class, and the distribution of histories is independent of the class. A successful trial affects a leaf exactly when the surviving edge lies on its ancestral path. The positive law in the statement is an arbitrary probability vector on the full pattern space. The [rational example](../checks/verify.py) uses uniform histories and verifies both forward laws at error probability 1/1024.
