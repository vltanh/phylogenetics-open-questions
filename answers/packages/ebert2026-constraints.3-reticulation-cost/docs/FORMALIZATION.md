# Proof map

The [manuscript](paper.pdf) specifies the model and includes the deductions surrounding the finite Lean statements. Each target `name` below is declared as `OrdinalLCA.name` in the indicated [implementation](../lean/OrdinalLCA/), with an independent statement `OrdinalLCAChallenge.name` in [Challenge](../lean/palomar/OrdinalLCA/Challenge.lean) and a proved wrapper in [Solution](../lean/palomar/OrdinalLCA/Solution.lean). The [comparison list](../lean/palomar/OrdinalLCA/comparator.json) and [formalization metadata](../lean/palomar/OrdinalLCA/formalization.yaml) use this order.

| Paper | Lean module | Declaration | Scope |
| --- | --- | --- | --- |
| Theorem 1 | [Base](../lean/OrdinalLCA/Base.lean) | `merge_mass` | The positive indegree excess of a converging path union equals its number of sources minus one. |
| Theorem 1 | [Base](../lean/OrdinalLCA/Base.lean) | `adjacent_interval_endpoint` | The only possible overlap of adjacent intervals is the selected lower source. |
| Theorem 1 | [Base](../lean/OrdinalLCA/Base.lean) | `guard_budget` | An injective assignment of nonfinal guards forces the asserted leaf budget. |
| Theorem 1 | [Main](../lean/OrdinalLCA/Main.lean) | `native_normal_iff_guards` | The native binary normal graph exists exactly at or above the guard threshold. |
| Theorem 1 | [Main](../lean/OrdinalLCA/Main.lean) | `normal_sharp` | A binary normal graph on the given labels attains the minimum binary reticulation count. |
| Theorem 1 | [Main](../lean/OrdinalLCA/Main.lean) | `binary_lower` | Binary indegrees force the reticulation count and tree-childness forces the leaf bound. |
| Theorem 1 | [Counts](../lean/OrdinalLCA/Counts.lean) | `binary_balance` | For binary normal graphs the order is fixed by the leaf and reticulation counts. |
| Theorem 2 | [Packing](../lean/OrdinalLCA/Packing.lean) | `packing_costs` | Antichain intervals with ordered targets give additive lower bounds on excess and capped reticulations. |
| Theorem 2 | [Lower](../lean/OrdinalLCA/Lower.lean) | `ordinal_lower` | Ordinal layers force an excess bound and a reticulation bound under any indegree cap. |
| Theorem 2 | [Lower](../lean/OrdinalLCA/Lower.lean) | `capped_guards` | A tree-child DAG with bounded indegree requires distinct extra leaves for partial mergers. |
| Theorem 3 | [Compact](../lean/OrdinalLCA/Compact.lean) | `compact_network` | Selected common ancestors yield a small phylogenetic network for arbitrary supported comparisons and each forbidden mode. |
| Theorem 4 | [Finite](../lean/OrdinalLCA/Finite.lean) | `phylo_order` | The order of any phylogenetic network is bounded by its leaf count and reticulation excess. |
| Theorem 4 | [Finite](../lean/OrdinalLCA/Finite.lean) | `finite_budget` | A given excess budget is feasible exactly when a bounded order test succeeds. |
| Theorem 4 | [Finite](../lean/OrdinalLCA/Finite.lean) | `minimum_excess` | Every feasible instance has a bounded exact minimum governing all budgets. |
| Theorem 5 | [Upper](../lean/OrdinalLCA/Upper.lean) | `block_upper` | Partitioning a compact model into blocks preserves LCAs and yields an explicit excess budget. |
| Theorem 5 | [Encode](../lean/OrdinalLCA/Encode.lean) | `cost_entropy` | An edge list and leaf labels bound the size of a mutually incompatible family at a given excess budget. |
| Theorem 5 | [Entropy](../lean/OrdinalLCA/Entropy.lean) | `table_realizable` | Every Boolean matrix of strict comparisons and forbidden rows has a rooted realization. |
| Theorem 5 | [Entropy](../lean/OrdinalLCA/Entropy.lean) | `table_lower` | Insufficient encoding capacity forces a matrix exceeding the prescribed budget in each forbidden mode. |
| Theorem 5 | [Extremal](../lean/OrdinalLCA/Extremal.lean) | `support_upper` | At support scale M at least four to the power s, a feasible budget is the floor of 24 M squared over s. |
| Theorem 5 | [Extremal](../lean/OrdinalLCA/Extremal.lean) | `support_lower` | For r equal to four to the power s and s at least six, a matrix needs more than the floor of r squared over 96s. |
| Theorem 5 | [Extremal](../lean/OrdinalLCA/Extremal.lean) | `scale_upper` | For every `m ≥ 4` the uniform budget applies to all feasible profiles of model size at most `m`. |
| Theorem 5 | [Extremal](../lean/OrdinalLCA/Extremal.lean) | `scale_lower` | For every `m ≥ 24578` a matrix of model size at most `m` witnesses the lower estimate. |

## Graph models

[Defs](../lean/OrdinalLCA/Defs.lean) uses a Boolean adjacency function on a topologically numbered finite set. `Below E x y` includes equality and means that `y` reaches `x`. The predicate `LCA` requires a common ancestor below every common ancestor. On a finite DAG this is equivalent to a unique minimal common ancestor. Uniqueness need only hold at pairs prescribed by the rows or by the mode.

[ProblemDefs](../lean/OrdinalLCA/ProblemDefs.lean) uses a finite support type with a map to endpoints in the label type. For a source instance take one element per distinct unordered supported pair, using either endpoint order. `conforms` decides reversibility by positive transitive closure, and `network` requires topological order, a root reaching every vertex and exactly the labelled leaves. `feasible` additionally requires `phylo` and bounds `branchMass` (excess). The mode is fixed across a problem. The arbitrary network results permit nonbinary vertices and shortcuts. Their input assumption of an existing network is weaker than an existing phylogenetic network. The transition from DAG feasibility to network feasibility is supplied by the source.

## Ordinal comparisons

[BoundDefs](../lean/OrdinalLCA/BoundDefs.lean) packages the unique marker LCAs, strict ordering and private marker exclusions in `specified`. The reduction of native rows to these predicates is in Section 2. [Packing](../lean/OrdinalLCA/Packing.lean) counts indegrees in disjoint antichain intervals. [Guards](../lean/OrdinalLCA/Guards.lean) and [Lower](../lean/OrdinalLCA/Lower.lean) use partial mergers above the focal leaf, with a maximal common descendant chosen above that leaf. A merger reached from only part of a layer cannot lie below a later layer. The private tips are supplied by tree-childness, and their injection into the extra labels is proved from the graph conditions. The elementary `guard_budget` target by itself takes an injection as input.

[Cell](../lean/OrdinalLCA/Cell.lean), [Indexed](../lean/OrdinalLCA/Indexed.lean) and [Wiring](../lean/OrdinalLCA/Wiring.lean) describe the binary splitter and successive mergers. [Degrees](../lean/OrdinalLCA/Degrees.lean), [Normal](../lean/OrdinalLCA/Normal.lean) and [Reach](../lean/OrdinalLCA/Reach.lean) establish the actual degrees, absence of shortcuts, tree-child property, paths and LCAs. [Counts](../lean/OrdinalLCA/Counts.lean) and [Labels](../lean/OrdinalLCA/Labels.lean) identify the leaf set and provide the labelling, with surplus labels placed in singleton layers below the prescribed layers. The Python construction puts surplus labels above the top splitter.

The binary level and galled-tree arguments, the unrestricted binary construction allowing stacked reticulations and the nonbinary constructions at arbitrary caps are paper proofs. The Lean lower bounds for caps apply to the stated DAG hypotheses, without a root requirement. Binary normal existence and simultaneous minimum binary reticulation count use the full graph construction.

## Arbitrary comparisons and worst-case bounds

[Restriction](../lean/OrdinalLCA/Restriction.lean) and [Compact](../lean/OrdinalLCA/Compact.lean) preserve supported LCAs and their ambiguity by keeping selected minimal common ancestors. `small_network` gives the stronger no-unary property used for routing. `compact_network` exports the resulting phylogenetic network. [Finite](../lean/OrdinalLCA/Finite.lean) proves the order bound and the equivalence between the unbounded witness condition and a finite test. The budget reduction is logical. The reference Python enumerator and the NP interpretation are independent of code extraction.

[BlockDefs](../lean/OrdinalLCA/BlockDefs.lean), [Routes](../lean/OrdinalLCA/Routes.lean) and [Ranking](../lean/OrdinalLCA/Ranking.lean) implement the predecessor subsets, arcs and topological translation. [BlockLca](../lean/OrdinalLCA/BlockLca.lean) proves `Routing.old_lca` and `Routing.no_new_lca`. [BlockGraph](../lean/OrdinalLCA/BlockGraph.lean) verifies the root, leaf set and degree condition. [ArcCount](../lean/OrdinalLCA/ArcCount.lean) bounds the routed excess by counting a cover of the arcs. [TableDefs](../lean/OrdinalLCA/TableDefs.lean) specifies one required or forbidden row for each Boolean matrix entry. [MatrixModel](../lean/OrdinalLCA/MatrixModel.lean) verifies the realization paths and the incompatibility of witnesses for distinct tables.

For `M = 1 + |X| + 2|P|`, the finite targets give the stated block estimate and, for `4^s ≤ M` with `s > 0`, a budget of `floor(24 M²/s)`. In every mode some table of order `r = 4^s` with `s ≥ 6` needs more than `floor(r²/(96s))` excess. It uses `2r+1` labels, `2r` supported pairs and `r²` rows. For `m ≥ 24578` and `k = floor(log₄ m)`, the worst minimum at `M ≤ m` exceeds `floor((m-2)²/(55296k))` and is at most `floor(24m²/k)`. The paper expresses this as an asymptotic rate and deduces a bound in the number of supported pairs alone by restriction to active labels.

## Reproduction

Run the [Lean checks](../lean/README.md) and `python3 -B checks/verify.py` from the package root for the Python checks. The signature generator checks the paired interfaces and comparator list. [Audit](../lean/scripts/Audit.lean) imports all library modules and Solution, calls `collectAxioms` on their declarations and checks that each target appears. It permits `propext`, `Classical.choice` and `Quot.sound`. Only the independent Challenge statements contain proof holes.

[General tests](../checks/general.py) exercise the modes, near-minimal examples, capped witnesses, disjoint antichain intervals, search against edge subsets and the block construction on nested and ambiguous predecessor sets. They compare every old pair's uniqueness and value across routing and test the Boolean square family against all its constructed witnesses at order two. The finite checks are independent of the general proofs.
