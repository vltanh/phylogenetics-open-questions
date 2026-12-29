# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/DominantTaxa/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/DominantTaxa/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/DominantTaxa/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Induced factors (`fac`) | [Factors](../lean/DominantTaxa/Factors.lean) | `factor_iff` |
| A bounded negative restriction (`alg`) | [Factors](../lean/DominantTaxa/Factors.lean) | `small_obstruction` |
| A cycle with no proper nonsingleton SN-set (`bar`) | [Barrier](../lean/DominantTaxa/Barrier.lean) | `unbounded_at_one` |
| The optimum on three taxa (`small`) | [Three](../lean/DominantTaxa/Three.lean) | `three_taxa` |
| The optimum on three taxa (`small`) | [Bound](../lean/DominantTaxa/Bound.lean) | `outgroup_bound` |
| Level and width at any valid split (`choice`) | [Adaptive](../lean/DominantTaxa/Adaptive.lean) | `factor_step` |
| Level and width at any valid split (`choice`) | [Greedy](../lean/DominantTaxa/Greedy.lean) | `greedy_width` |
| Adaptive width and obstructions (`adaptive`) | [Adaptive](../lean/DominantTaxa/Adaptive.lean) | `recursive_obstruction` |
| Adaptive width and obstructions (`adaptive`) | [Comparison](../lean/DominantTaxa/Comparison.lean) | `static_width`, `irreducible_width` |
| Representatives at clean labels (`clean`) | [Clean](../lean/DominantTaxa/Clean.lean) | `clean_rep`, `clean_support` |
| Local consequences of the tests (`chains`) | [Clean](../lean/DominantTaxa/Clean.lean) | `follow_three`, `branching_sn` |
| Bottom labels determine a placement (`anchor`) | [Anchors](../lean/DominantTaxa/Anchors.lean) | `first_bottom`, `position_test` |
| Deletion, collision and insertion (`restore`) | [Clean](../lean/DominantTaxa/Clean.lean) | `insertion_rows` |
| Deletion, collision and insertion (`restore`) | [Restore](../lean/DominantTaxa/Restore.lean) | `restore_fit` |
| Deletion, collision and insertion (`restore`) | [Anchors](../lean/DominantTaxa/Anchors.lean) | `ordered_collision`, `suppress_member` |

## Definitions and scope

[Defs](../lean/DominantTaxa/Defs.lean) defines a positive dense table `P a b c` for $ab|c$, SN-sets, representatives and the decomposition predicate `Width`. A `Network` is a finite binary acyclic digraph in topological order. A cap counts reticulations on biconnected vertex sets. For each requested triplet, `displays` asks for one spanning parent choice and one clade containing the paired leaves and omitting the outgroup. Feasibility includes a trivial singleton.

The static and adaptive level identities are threshold equivalences for every cap. Theorems about `Width` quantify over arbitrary finite split trees and each integer bound. Singleton and whole-set splits are allowed. The order of a terminal set is a lower bound if it has no proper nonsingleton SN-set, as in `unbounded_at_one`. Computing the least feasible level by increasing caps uses the universal network bound in the [paper](paper.tex).

[LayoutDefs](../lean/DominantTaxa/LayoutDefs.lean) defines `ReflectsAt` by requiring every displayed triplet through the chosen label to occur in the input. With `Covers`, this is cleanliness. The predicate `Follow` combines absence of one outgroup orientation with external cell equality. Its path interpretation in the paper is restricted to mandatory singleton exits when the table has at least four labels.

The predicate `Fits` is defined on a `Template` satisfying symmetry of the pair, same-side permission and a topological order condition. It checks position injectivity, side permissions and the precedence of a same-side outgroup. The bottom of each occupied side is its last label. The hypotheses of `ordered_collision` give an ordered subset larger than the occupied side count and the internal rows using a last label. The theorem `insertion_rows` extracts `InsertRows` from adjacency, ordered guards and external row transfers. Given these rows, `restore_fit` inserts a new label into an existing arc and preserves the occupied sides. Occupancy conditions for sinks and parallel arcs enter in the manuscript.

The graph conclusions concern binary acyclic networks and positive triplets. Lean gives the local placement arguments under explicit side permission and order hypotheses. The manuscript supplies the generator correspondence, chain decomposition, algorithm, cost bounds, examples separating the parameters and promise on omitted observations. Python is checked separately.
