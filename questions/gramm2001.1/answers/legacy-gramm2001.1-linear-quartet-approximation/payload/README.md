# A linear-factor approximation for minimum quartet inconsistency

**Claimed for the factor-n part of `gramm2001.1`.** Given one resolved topology per four-subset of n taxa, a deterministic polynomial-time algorithm returns a binary tree with at most n times the minimum number of errors. More generally, for every fixed positive c, the factor is at most cn for all sufficiently large n. The existence of a constant-factor approximation remains open. [Original question](https://doi.org/10.1007/3-540-48194-x_23).

Each candidate treats one taxon as outgroup and fits the resulting complete rooted triplet table. A constant-size backbone lets the rooted algorithm divide its remaining leaves into small groups. It guesses a bounded set of incorrect placements and solves one weighted rooted triplet problem on each edge. The edge problem has a marker for every leaf below that edge, so leaves attaching at different points along the edge receive their correct local costs. The exhaustive search degree is large. The guarantee is theoretical.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Prior work and credits](docs/CREDITS.md)

## Implementation and tests

The dependency-free Python implementation exposes `quartet_approx(labels, data)` in `checks/algorithm.py`. Labels are distinct nonnegative integers, reserving −1 for the local marker. Supply every sorted four-tuple as a key and either of the two displayed pairs as its value. The output is a binary tuple tree whose root can be suppressed. The defaults implement the paper's n guarantee. Smaller backbone and repair parameters allow finite experiments.

Run `python3 -B checks/verify.py`. It checked the cost decomposition on 105 decorated trees, all 225 pairs of rooted four-leaf restrictions, 1,050 three-anchor placement tests and 85 solver checks against finite oracles or exact consistent inputs. These finite tests do not exercise the large default search on hundreds of labels.

## Draft Lean and Palomar

The final 17-target interface is **uncompiled**. Twelve supporting theorems in the tree, counting and charging modules compiled locally during development. Five proof obligations remain in `QuartetApprox/Paper.lean`, one for each complete paper result. The package has not received an end-to-end kernel or axiom audit. The registry files describe a draft.

| Paper result | Lean statement | Verified supporting mathematics |
| --- | --- | --- |
| Theorem 1, rooted-to-quartet transfer | `anchored_approx` | Four-leaf witnesses, finite covering counts, anchor averaging and factor transfer |
| Lemma 2, small edge groups and bounded correction list | `good_backbone` | Nested DFS interval count, pinned product samples and weighted averaging |
| Lemma 3, weighted decomposition | `weighted_decomposition` | Pruned rooted-tree substitution and local invariance with at most two active fragments |
| Theorem 4, rooted approximation | `dense_rooted` | Weighted cut-chain charging and summation of independent local losses |
| Theorem 5, full quartet approximation | `quartet_linear` | The literal factor-n inequality |

The top-level predicate uses a deterministic finite-control tape machine, a polynomial step budget and an explicit input/output encoding. Pending work includes instantiating the geometric and counting lemmas on all labeled trees, proving full objective routing and implementing the promised machine simulations. [Challenge](lean/palomar/QuartetApprox/Challenge.lean) · [Solution](lean/palomar/QuartetApprox/Solution.lean) · [Paper targets](lean/QuartetApprox/Paper.lean) · [Metadata](lean/palomar/QuartetApprox/formalization.yaml).
