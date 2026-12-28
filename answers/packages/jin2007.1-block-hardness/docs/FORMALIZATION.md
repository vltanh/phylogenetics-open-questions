# Proof map

[Paper](paper.pdf) · [TeX](paper.tex) · [Target inventory](../lean/scripts/targets.json) · [Proof dependencies](paper_routes.tsv) · [Verification](../VERIFICATION.md)

[Main](../lean/FixedTreeParsimony/Main.lean) gives statements in `FixedTreeParsimony`. The [Challenge](../lean/palomar/FixedTreeParsimony/Challenge.lean) uses [definitions](../lean/FixedTreeParsimony/Defs.lean), [cut data](../lean/FixedTreeParsimony/CutDefs.lean) and [table types](../lean/FixedTreeParsimony/Tables.lean). The [Solution](../lean/palomar/FixedTreeParsimony/Solution.lean) instantiates the proofs at the same types in `FixedTreeParsimonyChallenge`. [Independent applications](../lean/scripts/Check.lean) elaborate the exact graft, padding and component statements against the Solution.

## What is quantified

The rooted binary `Tree` uses Boolean lists for addresses. A `Subdivision` embeds every address and supplies a simple directed path for every edge. Interiors are unlabelled, disjoint from the image of the tree and pairwise disjoint. Coverage is required for arcs and vertices. A `Site` specifies a Boolean for each natural label. Only observed labels constrain vertex states.

- `Augmentation.relaxed` requires a vertical subdivision, the budget, legal endpoints in the vertex set and a strict rank on the union of the arcs. This suffices for the lower bound. An extra arc entering the root is impossible since all vertices are reachable vertically.
- `Augmentation.valid` requires fresh, distinct endpoints of vertical indegree and outdegree one, disjoint arc sets, a rank and separate witnesses for both clocks. It permits passive unary points and adjacent reticulations. `Augmentation.reduced` rules out passive points. `Augmentation.pendant` requires reduction and a labelled vertical child at every event endpoint. In particular its recipients cannot be adjacent.
- `ChoiceDecision` uses one graph for the alignment. Each position has a switching and a state assignment. A relation on positions demands equal switchings. Within-block equivalence is the partition case, equality allows independent sites and the universal relation enforces a common switching. The results allow any relation. `PartitionDecision` uses `valid`, and `AugmentationDecision` asks for one common switching.
- In `partition_cut` and `distinct_cut` the admissibility predicate `A` can describe a different model. The hypotheses `narrow` and `wide` require inclusion of the valid pendant family and containment in the relaxed family. Neither requires a bound on the optimum. The certificates in the proof use one transfer per graph vertex. The path and co-parent applications use these inclusions as justified in the [source analysis](../SOURCE_AUDIT.md).

## Hardness construction

| Manuscript label | Lean result and mathematical content |
| --- | --- |
| `lem:screen` | `wiring_screen` gives a mask independent of the placement of site changes or the selected switchings. [Wiring](../lean/FixedTreeParsimony/Wiring.lean) separates the arc heads of the subdivision paths. [Screen](../lean/FixedTreeParsimony/Screen.lean) proves `min_positive` for every feasible witness at a nonconstant site and `partition_min` for replacing repeated occurrences by site minima. |
| `lem:encoding` | `encoding_size` gives exact taxon coverage without duplication and alignment length. [Codes](../lean/FixedTreeParsimony/Codes.lean) supplies the decomposition of branch costs by row and limb. |
| `lem:force` | [Decode](../lean/FixedTreeParsimony/Decode.lean) proves `Cut.must_hit` and `Cut.decode`. [Lower](../lean/FixedTreeParsimony/Lower.lean) derives `Cut.saturation` for the forcing columns. The lower bounds on disjoint paths and the global budget force the unique mark of a row to be a main pendant edge. |
| `lem:tests` | [Tests](../lean/FixedTreeParsimony/Tests.lean) derives `Cut.test_floor`, which [Lower](../lean/FixedTreeParsimony/Lower.lean) sums in `Cut.tests_bill`. Each limb contributes at least one. Equality forces both designated main edges to be marked. Opposite tests account for one saving per crossing. |
| `lem:floor` | `cut_floor` takes feasible site prices on an arbitrary relaxed augmentation. [Lower](../lean/FixedTreeParsimony/Lower.lean) decodes a cut and uses addition to compare the cap with the price sum plus crossing count. `partition_min` gives suitable prices bounded by the cost of any feasible collection of block witnesses. |
| `lem:pendant` | `cut_certificate` constructs a valid reduced graph with a common switching. [Buds](../lean/FixedTreeParsimony/Buds.lean), [Paint](../lean/FixedTreeParsimony/Paint.lean), [Upper](../lean/FixedTreeParsimony/Upper.lean) and [Pendant](../lean/FixedTreeParsimony/Pendant.lean) realize the limb costs, endpoints, ordering and clocks. |
| `thm:choice` | `partition_cut` proves the decision equivalence for all input edge lists with endpoints in range, any admissible family as above and any relation on positions. The bound \(k\le q\) ensures that natural subtraction of the requested cut from the cap is exact. |
| `cor:cut` | `fixed_tree_cut` specializes to independent sites and a common display. The value formula follows from the lower inequality for every feasible assignment and the attainable upper inequality for a maximizing cut. These inequalities apply even when every edge crosses. |
| `cor:rows` | `distinct_cut` states separation of all taxon pairs and the exact decision equivalence with the additive taxon charge. [Separate](../lean/FixedTreeParsimony/Separate.lean) gives the singleton costs and restricts a witness back to the original sites. |

## Ordinary tree parsimony

| Manuscript label | Lean result and mathematical content |
| --- | --- |
| `lem:graft` | `temporal_graft` constructs a valid network with exactly \(t-1\) transfers and a subdivision of the target with its dummy backbone. [Draw](../lean/FixedTreeParsimony/Draw.lean) assigns representatives, [Backbone](../lean/FixedTreeParsimony/Backbone.lean) identifies the common vertex set, [Strands](../lean/FixedTreeParsimony/Strands.lean) tracks pendant lineages and [Temporal](../lean/FixedTreeParsimony/Temporal.lean) gives legality and the display. The paper notes reduction and nonadjacency by inspection of the same construction. The exported type requires validity. |
| `lem:resolve` | [Resolve](../lean/FixedTreeParsimony/Resolve.lean) proves `Resolve.resolve` by growing a connected set and merging attached trees at the visited vertices. [Restriction](../lean/FixedTreeParsimony/Restriction.lean) handles the rooted attachment charge and restriction to original taxa. `Wiring.transport` extends words to a subdivision. |
| `thm:ordinary` | `single_block_reduction` is the threshold equivalence for arbitrary alignments on \(t\ge2\) taxa. [Restriction](../lean/FixedTreeParsimony/Restriction.lean) uses the anchor distance to pay the attachment edge. The reverse implication uses connectivity of the switching. |

## Transfer budgets and local optimization

| Manuscript label | Lean result and mathematical content |
| --- | --- |
| `lem:budget` | `quadratic_budget` bounds the transfer count for every reduced valid graph, even with adjacent recipients. [Budget](../lean/FixedTreeParsimony/Budget.lean) finds an original branch vertex per co-parent event time and identifies a donor by its time and original branch. |
| `lem:billing` | `arc_factorization` equates the partition threshold with a decision on transfer bits. [Toggle](../lean/FixedTreeParsimony/Toggle.lean) proves that the selected incoming arcs are precisely a switching and exchanges the finite cost sums. |
| `lem:switch` | `one_transfer_switchings` characterizes the edge sets under budget one. The baseline and all-transfer alternatives coincide when no event occurs. |
| `lem:star` | `three_component_cost` gives threshold equivalence to explicit choices of the graft state and the endpoint states for arbitrary natural-valued conditional tables. |
| `lem:messages` | `message_minimum` equates the sum of block minima with the existence of attainable block prices within the threshold. Each block uses the vertical costs or the optimized graft states. |
| `lem:bands` | `clock_bands` proves both implications for an equality relation touching a finite marked set and strict arcs respecting a bounded depth. [Clocks](../lean/FixedTreeParsimony/Clocks.lean) compresses to bands and expands using depth within even bands. |

## Scope

The finite statements above have kernel proofs. The input encodings, imported NP-completeness classifications, operation bounds, passive and reciprocal layers for certificate size, and implementation of the search algorithms are mathematical arguments or executable checks outside the Lean library. In particular `message_minimum` concerns supplied conditional tables and `clock_bands` concerns one clock system. The manuscript proves how the traversals obtain the tables and how the placement search combines the clock systems. The [independent checker](../checks/direct.py) scores explicit switchings and tests full directed graphs for comparison with the [search](../checks/exact.py).
