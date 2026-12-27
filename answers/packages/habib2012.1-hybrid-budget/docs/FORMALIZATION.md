# Proof map

The [paper](paper.pdf) and [Lean project](../lean/README.md) use the same finite network data. [Challenge](../lean/palomar/HybridBudget/Challenge.lean) and [Solution](../lean/palomar/HybridBudget/Solution.lean) import common definitions through [CombDefs](../lean/HybridBudget/CombDefs.lean). The comparison namespace is `HybridBudgetChallenge`. The library namespace is `HybridBudget`. The [metadata](../lean/palomar/HybridBudget/formalization.yaml) lists the theorem names in [Comparator order](../lean/palomar/HybridBudget/comparator.json).

## Semantics

[Defs](../lean/HybridBudget/Defs.lean) represents the vertex set by `Fin N.size`, the root by a vertex, arcs by a finite set of ordered pairs, and leaf labels by an optional natural number per vertex. `BinaryOn` requires acyclicity, root reachability, exactly the requested labels without repetitions, and the binary degree rules. The singleton root is allowed. `Retic` is indegree two. `LevelAtMost` counts hybrids reachable using undirected edges with an alternate path avoiding the edge in both directions.

`Triplet.valid` checks the three distinct labels. `Demands` permits either order of the closer pair. `Dense` combines validity with coverage of every triple. `Displays` uses an explicit switching and a vertex reaching the closer pair and excluding the third. `Feasible X T k r` quantifies over binary witnesses containing the input table, with caps $k$ on level and $r$ on total hybrids. Each demand has its own existential switching. The paper explains equivalence with the triplet-subdivision convention and the graph-theoretic interpretation of nonbridge components. Those equivalences are outside Lean.

## Theorems

The files listed below belong to [HybridBudget](../lean/HybridBudget).

| Paper | Proof files | Verified conclusion |
| --- | --- | --- |
| Lemma 1 | Frame, Bypass, Slim, NetworkGraph, Index, Export | `restrictWitness` preserves both bounds on any nonempty retained set. Suppression and deletion transport reachability, selected parents, nonbridge paths and the hybrid count. |
| Theorem 2 | Tables, Connect, ConnectLevel, Graft | `pruneSN` proves equivalence at every pair of budgets. `graft_budget` also permits a nonzero internal budget. |
| Theorem 3 | Equivalence, Diamond, Main | `coreExists` and `uniqueCore` give termination and uniqueness of terminal profiles up to inverse label maps preserving demands. |
| Lemma 4 | Spine, Universal | `universalLinear` builds the selectable branches and `universalBudget` supplies the product bound. |
| Theorem 5 | Cut, Freeze, Transfer, Normalize | `normalize_model` proves the joint minimum of the original cost, linear and cap-dependent bounds. `linearBudget` and `normalizedBudget` specialize it. |
| Theorem 6 | Lower, Sharp | `universalExact` characterizes both bounds for a table requiring every resolution on at least three taxa. |
| Lemma 7 | SearchDefs, Search | `vertexCount` gives the degree-sum identity including the singleton. `codeCount` counts ordered parent slots and optional labels. `encodes` covers every binary witness. |
| Theorem 8 | SearchDefs, Solver, Main | `exactSearch` proves that a budget is feasible exactly when `Solver.optimum` returns a cost at most that budget. `coreSearch` extends the equivalence to every finite chain of valid contractions. |
| Lemma 9 | Modules, Lower | `moduleTotalLower` proves the global lower bound by fixing the incoming choice at a lowest hybrid. |
| Theorem 10 | Modules, Lower | `moduleCapLower` establishes the impossibility of cap one and the general lower bound by splitting the module indices and hybrid choices. |
| Proposition 11 | Main | `modulesIrreducible` shows that every nonsingleton SN-set contains a complete ambiguous module and cannot satisfy the tree test. |
| Theorem 12 | Hierarchy, Stage, Patch, Paint, Paired, Pairing | `capTwoExact` and `capThreeOptimal` prove both directions for arbitrary binary macro trees. |
| Corollary 13 | Pairing | `cherryBound` bounds sibling pairs, `capThreeUpper` gives the sibling budget and `capThreeExact` its exactness when the maximum possible number of cherries occurs. |
| Theorem 14 | Board, BoardProof, Comb3, Comb4, Comb | `combOptimal` gives exact budget thresholds for the indicated caterpillars of three and four modules at caps at least four and five, respectively. |
| Theorem 15 | CombDefs, Comb, Graft | `packedUpper` and `packedOptimal` lift a sequence of SN contractions with specified local profiles to a bound and prove optimality when it meets the level lower bound. |

## How the graph arguments work

`Real` permits unlabelled sinks, unary vertices and isolated spare indices during construction. `Sel` selects one incoming arc wherever one exists. `to_raw` translates a binary witness into this representation, and `realize` deletes and suppresses vertices to recover a binary network without losing valid demands or increasing costs. Colours in `Marker` certify a switching by letting each vertex except the distinguished start select an incoming edge of matching colour. Finite acyclicity makes each marked path trace back to the start.

`separating_cut` finds a closed descendant region with one incoming edge and hybrids on either side whenever total cost exceeds the cap. `Fixed` retains free choices in one part and fixes the other to an arbitrary switching. The two graphs have complementary sets of hybrids. `projected` omits demands with both members of the closer pair inside, and retracts all other inside occurrences to a representative. This permits sparse tables in the normalization and exact-search results.

For modules, `Required` asks for internal resolutions and prescribed cross pairs on an arbitrary set of retained module indices. `Required.total` is the induction statement of Lemma 9. Both `moduleTotalLower` and `Required.scaled` use it directly. The latter proves $km\le(k-1)r$ in a subproblem with $m$ modules and $r$ hybrids. The [dependency record](route_differences.tsv) explains this use of the general lemma in place of its whole-table specialization.

`MacroProfile` assumes a binary macro tree witnessed by a network of count zero, with each module represented by its first label. `Stage` tracks which modules still have all three labels. In `Hierarchy.bottom_pair` a deepest vertex with at least two active modules has exactly two. `Share.Patch` places the branching and hybrid vertices of Figure 1 at these two macro leaves, preserving arbitrary side branches. `Stage.pairs` replaces their whole descendant cluster by one representative, recurses, then grafts the cluster using the additive cost bound.

`Comb` specifies the cross-module resolutions by their outgroup position. The order is 1, 0, then 2 or the pair 2 and 3. `Boards.Safe` checks a topological numbering, degree bounds, distinct tips and the hybrid budget. A paint mask marks the descendants of a vertex in a switching. `Boards.check` tests the root and local choices. `Boards.Design` supplies masks for internal pairs, for each module against a specified other module, and for the macro splits. In particular a module need not form a clade in any single switching to pass the cross-pair tests. The kernel checks the masks using `decide +kernel`. `board_suffices` assigns the actual taxa and constructs a witness by the normalization lemma.

`Packing` records the SN-sets, representatives, restricted profiles and a terminal tree budget. Its exactness result assumes the stated arithmetic equality and an original module profile. The paper explains how to obtain such a sequence from caterpillar clades.

## Algorithmic scope

`Solver.optimum` is an executable Lean definition. It searches all costs below the number of labels and returns `none` for infeasibility, or `some b` for minimum total $b$. Reachability uses finite successor-closed subsets. `Solver.passes` checks actual binary graphs, level, cost and display. The [Lean examples](../checks/Examples.lean) use the executable definitions.

The proof applies to any supplied chain of reductions. Generating reductions in polynomial time, retaining an attaining code during search, complexity bounds and the Python implementation are outside Lean. The [Python solver](../checks/solve.py) uses BUILD and pair closures, topologically ordered candidates, direct path checks, and explicit lifting. The macro mode uses constructive witnesses. At caps above three, it returns an optimum only when a construction attains the level lower bound. No claim is made for fixed-parameter tractability in $k$ alone.
