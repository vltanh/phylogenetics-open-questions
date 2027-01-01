# From Hamming counts to alignment data

The [standalone statements](lean/palomar/HammingPartitions/Challenge.lean) import Mathlib. The [solution](lean/palomar/HammingPartitions/Solution.lean) exposes the comparison targets under `HammingPartitionsChallenge`. The names below omit that namespace. Inside the library they are in `HammingPartitions`.

## Observations

In [Model](lean/HammingPartitions/Model.lean), a row is a word on `Fin r` and an alignment indexes words by `Fin n`. A count is a natural number. Site order and letter order within each site define `sameOrbit`. A sample is `identified` if every alignment with the same matrix is in its orbit. In `good`, a real additive function taking only the values zero and one on the sample has this property on the full word space. These are different conditions. Goodness implies identification.

`history` uses a prefix of a fixed selection of tips. The order can vary across models. `spread` is a finite mass inequality on a prefix and the restriction of the next word outside the selected positions. Equal position indices allow a single prescribed position. An event of zero mass requires no conditional probability. The quantifier for the simulation kernel precedes the law, the order, the refresh bound and the test function.

| Article | Targets | Proofs |
| --- | --- | --- |
| Local test | `local_obstruction`, `test_bound` | [Spread](lean/HammingPartitions/Spread.lean) |
| Dimension induction | `randomized_span_rigidity` | [Probability](lean/HammingPartitions/Probability.lean) |
| Uniqueness of the orbit | `hamming_identifies_partitions` | [Identification](lean/HammingPartitions/Identification.lean) |
| Likelihood factor and simulation | `orbit_likelihood`, `hamming_risk_transfer` | [Risk](lean/HammingPartitions/Risk.lean) |
| Experiment comparison | `hamming_decoder_probability`, `hamming_experiment` | [Results](lean/HammingPartitions/Results.lean) |

## Tree experiments

[TreeModel](lean/HammingPartitions/TreeModel.lean) reads paths from the leaf towards the root. A mark on an edge gives that edge an independent uniform letter. A tip uses the letter at its first mark, or the root letter if there is no mark. A fresh path is an initial list segment whose edges occur on no earlier selected path. The product in `freshPaths` is over the set of distinct edges in this segment.

| Article | Targets | Proofs |
| --- | --- | --- |
| Conditional letter probabilities and site products | `mask_independence`, `symmetric_tree`, `iid_experiment` | [Masks](lean/HammingPartitions/Masks.lean), [Paths](lean/HammingPartitions/Paths.lean), [Sites](lean/HammingPartitions/Sites.lean) |
| Main theorem | `tree_experiment`, `pendant_paths`, `error_exponential` | [Tree](lean/HammingPartitions/Tree.lean), [Packing](lean/HammingPartitions/Packing.lean), [Rate](lean/HammingPartitions/Rate.lean) |
| Theorem A | `parent_paths`, `internal_experiment` | [Packing](lean/HammingPartitions/Packing.lean), [Internal](lean/HammingPartitions/Internal.lean) |

For an unrooted binary tree, root at an internal vertex and include a stem carrying a uniform starting state. Index the incoming edges in ancestral order. Each tip list begins with its own edge and the edge entering its parent. In `internal_experiment`, take the maximum number of leaves per parent to be two. These steps relating unrooted binary trees to the list hypotheses are on paper.

## Prescribed confidence

[Decision](lean/HammingPartitions/Decision.lean) represents a randomized decision as a distribution on deterministic maps. Under the joint success criterion the payoff factors across independent instances.

| Article | Targets | Proofs |
| --- | --- | --- |
| Finite prior and product bound | `hard_prior`, `amplify` | [Minimax](lean/HammingPartitions/Minimax.lean), [Product](lean/HammingPartitions/Product.lean) |
| Anchor word conditioned by relabeling | `anchor_simulation` | [Anchor](lean/HammingPartitions/Anchor.lean) |
| Theorem B | `scaffold_length`, `confidence_amplification` | [Rate](lean/HammingPartitions/Rate.lean) |

The premise `attach` passes a large-tree success guarantee to simultaneous success on the component instances, allowing deletion of excess observations. The paper proves it by joining trees and sampling the retained vertices jointly. The anchor transformation is verified separately. See the [audit](docs/REPORT.md) for the limits of this reduction.
