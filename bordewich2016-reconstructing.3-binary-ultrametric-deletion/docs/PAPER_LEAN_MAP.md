# Paper–Lean correspondence

**Status: source-reviewed draft, uncompiled.** This map describes the actual statements in the supplied source. It is not a report of successful elaboration, kernel checking or Comparator execution.

The library namespace is `BinaryUltrametricDeletion`; the independent target namespace is `BinaryUltrametricDeletionChallenge`. Exact target headers and the fixed definitions are generated from the library by `lean/scripts/sync_palomar.py`. `interface_manifest.json` lists all 37 copied definitions and 39 target headers with their source hashes.

## Representations and conventions

| Paper object | Lean object | Exact correspondence |
| --- | --- | --- |
| Graph vertices `1,…,n` | `Fin n` | Add one to the natural-number value to recover the paper index. |
| Taxa `uᵢ,wᵢ` | `Label n := Fin n × Bool` | `true` is `u`; `false` is `w`. There are exactly `2n` labels. |
| Joining height `Hⱼ/2` | `crossHeight n i j = 4*n + max i.val j.val + 1` | Natural labels store twice the tree height. |
| Integer metric and singleton input | `reductionDistance` and `DisplaysSingleton` | Entries are natural numbers, cast into real path-length sets. |
| Retained taxa | `retained K := univ \ K` | Cardinality is exactly `2*n − K.card`. |
| Rooted equidistant DAG | `WeightedRootedDAG` | Actual edges, a strict topological rank, root, parent existence, nonnegative real lengths, injective terminal labels, and equidistance on every actual root-to-labelled-leaf path. Root reachability follows from the rank and parent conditions. |
| Simple up-down path | `DirectedPath`, `WeightedRootedDAG.UpDown` | Two actual directed paths; both vertex lists have no repetitions and their intersection is exactly their common peak. |
| Entire set of path lengths | `WeightedRootedDAG.distanceSet` | The set of all `UpDown.weight` values, not one selected path or an extremum. |
| Positive binary tree | `HeightTree`, `HeightTree.WellFormed` | An inductive full binary tree with disjoint leaf sets and strictly decreasing natural height labels on every edge. |
| Actual edge/path lengths | `edgeLength`, `rootPathLength`, `pairPathLength` | Rational sums of `(parent height − child height)/2`, proved equal to the height-based distance formula. |
| Same tree as a network | `HeightTree.treeDAG` in `Bridge.lean` | Actual finite graph positions, parent arcs, positive real lengths, labelled terminals and equidistance. |
| Source-class certificate | `IsPositiveBinaryTreeDAG` | Unique parentage, positive arcs, and every vertex either a labelled leaf or a vertex with exactly two distinct children. Terminal completeness, the tree-child property and root branching are derived. |
| Arbitrary-class theorem | `realization_class_budget_iff` | Explicit inclusion hypotheses: the class admits actual positive binary DAG witnesses with at least two labels and every admitted witness is an actual equidistant DAG. |

The source paper defines distance sets on distinct pairs. The formal model also includes the diagonal. `distanceSet_self` proves that the actual diagonal path set is `{0}`, and `displaysSingleton_of_offDiagonal` proves the convention is equivalent. No extra observation is assumed.

The broad DAG necessity model intentionally permits more networks than the original binary tree-child model. This strengthens the lower bound. The upper bound is proved for literal positive binary graph witnesses, including exact equality of all path-length sets and the original structural conditions. The class theorem uses `2 ≤ n` and requires admission only of witnesses with at least two leaves. It therefore does not depend on how the original source treats one-leaf or empty networks.

## Statement correspondence

| Paper statement | Library declarations | Scope |
| --- | --- | --- |
| Lemma 2.1, singleton necessity | `WeightedRootedDAG.singleton_impliesUltra`; `hasDAGRealization_isUltraOn` | Proved from selected parents, actual arborescence paths, finite-rank LCAs and equidistance. Ultrametricity is not a model field. |
| Lemma 2.1, path-set convention | `WeightedRootedDAG.distanceSet_self`; `WeightedRootedDAG.displaysSingleton_of_offDiagonal` | All-pairs and distinct-pairs conventions agree. |
| Proposition 3.1, metric bounds | `reductionDistance_self`, `reductionDistance_symm`, `reductionDistance_bounds`, `reductionDistance_pos`, `reductionDistance_strict_triangle` | Exact integer interval, symmetry, positivity and strict ordinary triangle inequalities. The `5/4` aspect ratio is the scalar quotient of the proved bounds. |
| Proposition 3.1, canonical hierarchy | `canonicalDistance_ultra`, `canonicalDistance_no_equilateral` | Strong triangle inequality and exclusion of an equilateral distinct triple. |
| Lemma 3.2, lower solution map | `deletionCover_isVertexCover`, `card_deletionCover_le`, `dag_deletion_gives_cover` | Every actual feasible network deletion projects to a no-larger graph cover. |
| Lemma 3.3, surviving entries and cost | `reductionDistance_eq_canonical_of_cover`, `card_coverDeletions` | The normalized deletion removes all modified entries and has exactly the cover's size. |
| Lemma 3.3, positive tree and actual path sums | `HeightTree.edgeLength_pos`, `HeightTree.rootPathLength_eq`, `HeightTree.pairPathLength_eq`, `canonical_tree_witness`, `coverDeletions_hasPositiveBinaryTree` | A concrete inductive tree, with actual positive rational arc sums. |
| Lemma 3.3, full graph realization | `positiveBinaryTree_hasPositiveDAGRealization`, `positiveBinaryDAG_hasDAGRealization`, `positiveBinaryTree_hasDAGRealization`, `coverDeletions_hasPositiveBinaryDAG` | Uses `Bridge.lean` to translate the constructed tree to an actual finite DAG with a positive binary certificate and exact singleton sets. |
| Theorem 4.1, exact budgets | `ultraDeletionAtMost_iff_coverAtMost`, `dagDeletionAtMost_iff_coverAtMost`, `positiveBinaryDAG_budget_iff_coverAtMost`, `realization_class_budget_iff` | Equality of feasible deletion budgets with feasible Vertex Cover budgets, including both concrete graph endpoints and every intervening class. |
| Theorem 4.1, exact minimum | `ultraDeletion_minimum_iff_cover_minimum`, `dagDeletion_minimum_iff_cover_minimum`, `realization_class_minimum_iff` | Equality of minima is represented by equivalence of `IsLeast` on the respective budget sets. |
| Theorem 4.1, retained taxa and independent sets | `card_retained`, `cover_iff_complement_independent`, `retained_cover_size_independentComplement`, `coverAtMost_iff_independentAtLeast` | Formal cardinality and complement identities imply the displayed `2n−τ(G)=n+α(G)` optimum. |
| Theorem 4.1, solution normalization | `normalize_dag_deletion` | Any feasible deletion has a no-larger normalized deletion keeping every anchor, together with an explicit binary tree witness. |
| Corollary 4.2, invalid-input promise | `full_ultrametric_iff_edgeless`, `realization_class_full_iff_edgeless` | Full realizability is equivalent to the graph being edgeless. |
| Corollary 4.2, NP-hardness | Exact budget equivalences, plus cited Karp result | The finite reduction is formalized. Turing-machine complexity, Vertex Cover NP-hardness and polynomial encoding-time estimates are cited mathematical consequences, not encoded complexity classes. |
| Corollary 4.3, approximation transfer | `dag_deletion_gives_cover` and exact-minimum targets | The source proves the two inequalities used in `|C(K)| ≤ |K| ≤ ρτ(G)`. Scalar postcomposition and the cited Khot–Regev conditional hardness theorem are explanatory consequences, not separate formal algorithms. |

Internal bridge lemmas prove that every vertex is labelled or has two children, that all terminals are labelled, that every nonroot has a unique parent, and that every arc is positive. Unique-parent path lemmas show **every** up-down weight agrees with the structural LCA formula. The forward network realization does not stop at constructing one path of the required length.

## Independent Palomar environments

`Challenge.lean` imports only Mathlib and reproduces the fixed definitions under their original qualified names. This is necessary for nominal inductive/structure types: merely copying them under a different namespace would create different types. The Challenge contains only the 39 intentional target holes and no proof-library theorem bodies.

`Solution.lean` imports `BinaryUltrametricDeletion.Main`, uses the original definitions, restates the exact target headers in the same Challenge target namespace, and discharges them with the library proofs. Challenge and Solution are built in separate environments and must not be imported together.

The synchronizer and static validator check literal definitions, exact headers, imports, source admissions, metadata and pinned dependencies. They do not execute Lean or establish definitional equality through the kernel. The supplied future Comparator and axiom-audit commands perform the subsequent formal checks.
