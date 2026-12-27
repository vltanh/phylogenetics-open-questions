# Proof map

The [manuscript](paper.pdf) and [Lean library](../lean/ReflectiveLevel) use finite rooted binary networks. The comparison namespace is `ReflectiveLevelChallenge`. The [target list](../lean/scripts/targets.json) pairs public theorem names with TeX labels and [metadata](../lean/palomar/ReflectiveLevel/formalization.yaml) gives the numbered statements in [Comparator order](../lean/palomar/ReflectiveLevel/comparator.json).

## Graph conventions

[Defs.lean](../lean/ReflectiveLevel/Defs.lean) uses vertices `Fin s`, a chosen root, a label map and a finite set of arcs. `Binary` checks reachability, acyclicity, a bijection onto the sinks and degree types, allowing the singleton. `Displays` gives four directed path lists with explicit allowed intersections. `Biconnected` tests induced connectivity after deletion of any one vertex for sets of size at least three. `LevelAtMost` bounds reticulations on all such sets. `ConsistentCap` asks for inclusion, `ReflectCap` for equality and `Reflective` for an exact witness at some finite cap.

`Frame` and `Real` admit intermediate unlabelled sinks, unary vertices and isolated indices. `Sel` chooses one incoming arc at each nonsource. `Close` asks for a clade containing the pair and excluding the third, and `Shown` applies it to distinct labels. The path model and switching model are equivalent by `display_eq` in Display, using Walk. The block and bridge-deletion bounds are equivalent by `cap_iff` in Blocks, using NetworkGraph and Cut.

## Statements

The module names refer to [ReflectiveLevel](../lean/ReflectiveLevel). The [dependency record](route_differences.tsv) identifies uses of general lemmas inside proofs where the manuscript cites a specialization.

| Paper | Lean declarations and modules | Scope |
| --- | --- | --- |
| Lemma 1 | `restriction_preserves_profile`, `restriction`, `realize` in Results, Export, Bypass, Slim and Index | Arbitrary injective relabelling after restriction preserves the full profile on retained labels. Simplification bounds the reticulation count as well as the level. |
| Theorem 2 | `exact_profile_bound`, `sn_trivial_reticulation_bound`, `budget_iff` in Results, Cost, Cut, Freeze and Transfer | A separating bridge permits fixing choices on a side without changing the full profile. The bound needs SN-triviality of the contained table. |
| Lemma 3 | `canonical_hierarchy`, `least_closure`, `pair_closure` in Results, Hierarchy and Closure | Finite indexing, bounded closure iteration and a generating pair for every nonsingleton SN-set of a dense table. |
| Lemma 4 | `quotient_trivial`, `reflective_uniform`, `Node.inherited` in Results, Hierarchy and Uniform | A quotient is SN-trivial. Exact reflection gives uniformity and an inherited reflector by restriction. |
| Theorem 5 and Proposition 6 | `factor_containment`, `factor_with_nonempty`, `factor_reflection`, `empty_taxon_counterexample` in Results and Factor, using Assembly, Contract, Connect, ConnectLevel and Graft | Both cap criteria follow by taking representatives and grafting. Without nonemptiness the empty instance has no witness although every local test is vacuous. |
| Lemmas 7 and 8 | `universal_cap`, `binary_size`, `code_count`, `complete_test` in Results, Spine, Universal and Search | Selectable branches, degree sums and completeness of the parent code test with a total budget. |
| Corollary 9 | `local_certificates` in Reduction | Local codes suffice with the smaller of the level bound and arity minus one. |
| Lemma 10 | `comb_profile`, `tree_skeleton` in Reduction and Scaffold | An ordered caterpillar and tree substitutions realize the fixed labels and ports. |
| Theorem 11 | `full_input` in Reduction, using Signals, SelectNode, SelectMask, Circuit, Assignments and ExactPlacement | Independent choices at ports reflect the entire table. Every proper nonsingleton subset fails the SN condition. |
| Theorem 12 | `cover_upper` in Reduction, using Controls and ControlMasks | A cover produces a binary graph of total cost at most $M+4\lvert C\rvert+3$. The switching proof accounts for the shared choices. |
| Theorem 13 | `cover_lower` in Reduction, using Charge, Terminal, Stations and CoverLower | Long fixed chains force a repeated side. Each nonterminal reticulation can be charged through at most two incoming arcs, yielding the copied covers. |
| Theorem 14 | `cover_equivalence`, `vertex_cover_reduction`, `instance_size` in Reduction | A loopless endpoint array, arbitrary injective order and default vertex define a reflective SN-trivial instance. Its containing cap is feasible exactly at yes instances of Vertex Cover. |
| Theorems 15 and 16 | `cover_rounding`, `cover_distortion` in Rounding | Recover a cover for every level, bound its additive error and read the optimum by integer division. |
| Lemma 17 | `cubic_distortion` in Rounding | The cubic degree and cover inequalities give the L-reduction constants. |
| Lemma 18 | `recover_access`, `recover_mobile` in Rounding | Test placement and mobility using triplet membership alone. |
| Lemma 19 | `cubic_approximation` in Rounding | Transfer bipartite and greedy component bounds to the approximation ratio. |
| Lemma 20 | `detect_run` in Detection, using Order | Comparable link reachability is equivalent to a bounded-depth path recurrence. |
| Theorem 21 | `large_run` in Bands, using Stems, Sides and Probes | The monotone probe score forces a run above the size threshold. |
| Theorem 22 | `shorten_run` in Kernel, using Loose, Splice and Expansion | Removal preserves the promise, cherry-freeness and the total budget. Insertion uses a pair of retained labels on a common side. |
| Proposition 23 and Theorem 24 | `verdict_exists`, `verdict_correct`, `level_test` in Search | The reduction relation admits a verdict. Every such verdict is correct on promised cherry-free tables, and quotient acceptance characterizes the containing cap. |
| Theorem 25 and Corollary 26 | `rank_one_rigidity`, `cap_one_agreement` in Results, Rank, Clades and Agreement | A fixed arm or span of the reflecting switchings would give a forbidden SN-set if the local witness added an orientation. |
| Theorem 27 | `five_taxon_gap` in Results, using Masks, Ancestors, Design, Witnesses, FixJoin and GapLower | Kernel evaluation checks both graph tables. Fixing a lowest reticulation rules out a level-two reflector. |
| Corollary 28 | `graft_gap`, `arbitrary_size_gap` in Amplify | Substitution along a surjection, with induced tree profiles on the fibres, preserves both optima. |

## The reduction

[HardDefs.lean](../lean/ReflectiveLevel/HardDefs.lean) uses `D → Bool → V` for an edge index and its endpoints. The nonempty vertex set is represented by a chosen default vertex `d`. The map `order` ranks each element of `Fin 4 × V` in a caterpillar with one more position than its greatest possible index. Omitted positions disappear by restriction. For the explicit polynomial transformation, choose the lexicographic index and use `Fin (4 * |V| + 1)`.

`Hard.table` applies `Hard.Input` at length $5B+4$ and cap $B=M+4k+3$. The definition requires every orientation when at least two members of the query are mobile. Otherwise it asks whether an allowed assignment puts the triple in the fixed tree. Only the mobile in the query needs a choice. Any such choice extends to all remaining mobiles by assigning their distinguished zone. The construction for covers uses a shared supply and paired ports for the two groups. Repeated output use is realized by adding a copy of an existing output and a fresh selected descendant, followed by graph normalization.

For the lower bound, `Hard.Fresh` excludes auxiliary reticulations anywhere between a site stem and a candidate vertex. `Hard.Tokens.unique` uses the forced marker paths to rule out incomparable parent landmarks at a terminal. `Hard.fees` takes the union of fresh sites at incoming tails of auxiliary reticulations. Equivalently these are the sites reaching an auxiliary reticulation, by taking the first one reached. The resulting bound applies to every containing witness, regardless of extra displayed rows.

## Formal scope

The finite assertions quantify directly over networks, profiles, assignments and codes. The Lean predicate `Verdict` describes the terminating choices and output of the search. It is a logical relation. The [Python implementation](../checks/solve.py) searches topologically numbered graphs, permits extra safe thinning below the size threshold and first tries a direct caterpillar witness on ambiguous instances. The [independent reduction code](../checks/reduction.py) constructs the table and witnesses and traces lineages to verify their profiles.

The tree reconstruction and component algorithms of [approximate.py](../checks/approximate.py), the proof of the component bounds from regularity, the complexity of Vertex Cover, sparsification, the time for generating the explicit table and checking certificates, the asymptotic bounds and the implementations in Python are outside Lean. The [source audit](SOURCE_AUDIT.md) gives the supporting literature.
