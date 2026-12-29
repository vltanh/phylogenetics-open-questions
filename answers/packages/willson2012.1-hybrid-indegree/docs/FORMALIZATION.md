# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/HybridIndegree/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/HybridIndegree/Challenge.lean) imports definitions and the [Solution](../lean/palomar/HybridIndegree/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:main` | [Displayed](../lean/HybridIndegree/Displayed.lean) | `normal_network_tree_average_identifiable` |
| `thm:rank` | [Unknown](../lean/HybridIndegree/Unknown.lean) | `external_rows_recover_inheritance` |
| `thm:rank` | [Unknown](../lean/HybridIndegree/Unknown.lean) | `unknown_inheritance_from_observed_rank` |
| `thm:rank` | [Mixed](../lean/HybridIndegree/Mixed.lean) | `mixed_inheritance` |
| `thm:forks` | [PrivateForks](../lean/HybridIndegree/PrivateForks.lean) | `unknown_inheritance_from_private_forks` |
| `thm:interval` | [OneFork](../lean/HybridIndegree/OneFork.lean) | `one_side_interval` |
| `thm:fibers` | [StarResults](../lean/HybridIndegree/StarResults.lean) | `star_observations_iff` |
| `thm:fibers` | [StarResults](../lean/HybridIndegree/StarResults.lean) | `star_fiber_reweight` |
| `thm:fibers` | [StarResults](../lean/HybridIndegree/StarResults.lean) | `star_reweight_observations` |
| `thm:fibers` | [StarResults](../lean/HybridIndegree/StarResults.lean) | `star_positive_reweight_iff` |

Lean constructs the normal graph and proves the full positive interval fiber using the independent displayed-tree expectation. The other graph theorems cover specified, mixed and unknown inheritance, including the private-fork criterion. The auxiliary star fiber theorem uses its explicit algebraic distance map. Its graph interpretation and the implementations are outside Lean.

## Proof details

[Model](../lean/HybridIndegree/Model.lean) establishes the finite covariance recurrence and its uniqueness. [Displayed](../lean/HybridIndegree/Displayed.lean) derives it from the explicit average over independent parent choices. [Recovery](../lean/HybridIndegree/Recovery.lean) proves the normal witness and hybrid identities and recovers all heights. [Positive](../lean/HybridIndegree/Positive.lean) uses the common-ancestor dependence of the kernel to prove positive definiteness at incomparable vertices with positive incoming weights.

For the counterexample, [OneForkDefs](../lean/HybridIndegree/OneForkDefs.lean) fixes the parent sets and observed vertices. [OneForkGraph](../lean/HybridIndegree/OneForkGraph.lean) proves normality, the side condition, and positivity on the open interval. [OneForkKernel](../lean/HybridIndegree/OneForkKernel.lean) verifies the entire common-path table by the same recurrence as the displayed-tree law. [OneForkInverse](../lean/HybridIndegree/OneForkInverse.lean) recovers the free probability from any competing assignment and invokes the specified-inheritance result. The probabilities of a parent law are compared only on arcs of the graph. [Star](../lean/HybridIndegree/Star.lean) contains the algebraic star calculation.
