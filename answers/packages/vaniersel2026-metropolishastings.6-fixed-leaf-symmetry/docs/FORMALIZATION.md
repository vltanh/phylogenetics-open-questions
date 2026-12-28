# Proof map

The [manuscript](paper.pdf) and [source](paper.tex) use the rooted simple model of [van Iersel et al., Definitions 7 and 9](https://arxiv.org/abs/2608.12430). A target `FixedLeafSymmetry.name` in the [Solution](../lean/palomar/FixedLeafSymmetry/Solution.lean) delegates to `FixedLeafSymmetry.Proof.name` in [the library](../lean/FixedLeafSymmetry/). The [Challenge](../lean/palomar/FixedLeafSymmetry/Challenge.lean) includes the definitions from `Defs` and imports only Mathlib.

## Model

* `Net n` is a finite directed multiplicity matrix. Its kinds are root, tree vertex, reticulation and leaf with label in `Fin n`. Row and column sums impose the binary degrees. There is exactly one root and one vertex with each leaf label. A strictly increasing natural height witnesses acyclicity. Such a height exists on a finite DAG by topological ordering.
* `Net.Simple` requires multiplicities at most one. `Net.Iso` is a kind-preserving equivalence preserving the matrix, so automorphisms fix leaf labels pointwise. `Net.Symmetric` asks for a moved vertex. Permutations of parallel copies alone have no effect. `Net.order` counts the vertex automorphisms.
* `Tier n r` quotients the rank-`r` networks by the existence of such an isomorphism. `Tier.rep` chooses a representative. The rank, symmetry, simplicity and order are invariant. No internal numbering or topological ordering is counted as part of the topology.
* `total` and `moved` count all classes and their symmetric subset in the auxiliary model. `simple`, `symmetric` and `rigid` count the simple classes, their symmetric subset and the complementary simple classes. `weight` sums reciprocal orders of simple classes, assigning zero mass to nonsimple classes. `probability` is the real quotient of `symmetric` by `simple`, zero on an empty tier. Positivity for all positive leaf counts and ranks at least two is proved.

## Numbered results

| Manuscript label | Lean result and argument |
| --- | --- |
| `lem:model` | `network_model` in `Tier` uses `Model` for degree sums and a finite encoding. `Net.count_trees` in `Chord` extracts the tree count. |
| `lem:fold` | `folding` in `Count` covers the symmetric classes by connected regions of smaller networks. `Swap` selects an involution of minimum support. `Boundary` and `Fold` project the boundary and moved pairs while checking the degrees and a strictly increasing height. `Pattern` proves the rank loss, connectivity and bounded fibres. `Code` proves that agreement on the local records gives an isomorphism. `Net.Pattern.count` inducts on the remaining records. |
| `lem:parallel` | `parallel_bound` in `Parallel` uses `Peel` to record a marked double by its contracted ordered endpoint pair. A second mark is available precisely for the sole double. |
| `lem:growth` | `growth` in `Growth` uses `Arc` and `Insert` for the admissible ordered arc pairs. `Restrict` recovers a base isomorphism from two flags over the same mark. `Net.Flags.per_mark` bounds their combined weighted contribution. |
| `lem:positive` | `weight_pos` in `Seed` starts from a one-leaf simple rank-two network and inserts leaves and reticulations. `denominator_pos` in `Upper` compares the weight and simple count. |
| `thm:upper` | `uniform_moved` and `uniform_upper` in `Upper` use `Estimate.Control.next` to propagate the simultaneous bounds. `Estimate.uniform` and `Estimate.adjacent` in `Uniform` handle the uniform starting constant and two growth steps. |
| `cor:limits` | `fixed_leaf_limit`, `fixed_leaf_conjecture_false` and `growing_leaves_limit` in `Upper` use `along_sizes` and uniqueness of limits. |
| `lem:deletion` | `delete_bound` in `Delete` applies the tree-to-reticulation arc count from `Chord`. `Undo` suppresses the two vertices, allowing coincident ordered bypasses. |
| `lem:cross` | `crossed_bound` in `Cross` uses `Bud` to expand a marked tree vertex. `Recognize` conjugates the transposition of the new tree vertices to identify them in any isomorphic expansion of another rigid base. |
| `lem:compare` | `rigid_comparison` in `Lower` compares the larger model to the rigid simple count through the geometric sum and the upper probability estimate. |
| `thm:rate` | `uniform_lower` and `sharp_rate` in `Lower` give positive absolute constants and a single threshold in the sum of leaf count and rank. The lower estimate uses deletion at consecutive ranks and the crossed cherry. The fixed-leaf rate follows by elementary comparison of the rational function with the reciprocal rank. |
| `thm:bias` | `sampling_bias` in [Bias](../lean/FixedLeafSymmetry/Bias.lean) sums the positive excess of normalized reciprocal weights over uniform weights. When at most half the simple classes are symmetric, the excess occurs on the rigid classes. |
| `cor:bias` | `bias_rate` combines the resulting comparison with the uniform bounds and positivity to give the sharp order for total variation. |
| `cor:multi` | `multigraph_rate` uses the folding estimate for the upper bound and compares the multigraph denominator with the rigid count for the lower bound. |
| `cor:log` | `leading_counts` in `Log` uses `Scale.steps` and `Scale.rigid_error` for eventual positivity and the accumulated logarithmic error, then transfers the estimate by the crossed cherry. |
| `lem:action` | `parent_order_divisibility` in `Main` is the free action count. `order_divides` in `Orders` instantiates it on the parent choices of a simple network. |
| `lem:port` | `port_pairing_count` in `Main` is the finite weighted inequality. `topology_bound` in `Ports` proves the hypotheses for the simple classes using labelled port matchings. |
| `lem:permutation` | `permutation_family_count` in `Main` uses injectivity on permutations. |
| `lem:mult` | `gadget_multiplicity_count` in `Main` identifies the bounded vectors of given sum with a finite antidiagonal. |
| `lem:family` | `gadget_family_count` in `Main` counts the images of a recoverable expansion of a finite family. |
| `lem:marks` | `weighted_growth_step` in `Main` compares finite rational sums with the displayed marked-weight equality as hypothesis. |
| `lem:contract` | `contractible_gadget_weight` in `Main` normalizes a marked-weight identity under positive denominators. |

## Scope

The uniform bounds and limits are about the concrete quotient. The proof constructs the insertion and deletion maps, the folded networks, the code and the crossed cherries. Its growth estimate uses a bound per marked arc, so it does not assume the marked-weight equality from the conditional finite lemma.

The permutation-chain example, the serial block identification with automorphism order `4^j`, its sublinear multiplicity consequence and the block-specific marked-weight identity are manuscript arguments. The examples illustrate the finite counting lemmas. The labelled theorem statements specify their injection and identity hypotheses. The [executable checks](../VERIFICATION.md) exercise particular examples and enumerate small tiers. The limit proofs use no census data.
