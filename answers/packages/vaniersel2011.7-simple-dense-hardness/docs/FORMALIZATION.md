# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/SimpleTriplets/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/SimpleTriplets/Challenge.lean) imports definitions and the [Solution](../lean/palomar/SimpleTriplets/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:clades` | [Verified](../lean/SimpleTriplets/Verified.lean) | `common_clade_test` |
| `lem:clades` | [Verified](../lean/SimpleTriplets/Verified.lean) | `prime_sn_trivial` |
| `thm:simple` | [Simplicity](../lean/SimpleTriplets/Simplicity.lean) | `data_well_formed` |
| `thm:simple` | [Simplicity](../lean/SimpleTriplets/Simplicity.lean) | `simple_from_sn` |
| `thm:simple` | [Simplicity](../lean/SimpleTriplets/Simplicity.lean) | `every_witness_simple` |
| `lem:stack` | [Stack](../lean/SimpleTriplets/Stack.lean) | `stacked` |
| `lem:out` | [Outgroup](../lean/SimpleTriplets/Outgroup.lean) | `separated_outgroups` |
| `lem:mark` | [Wrap](../lean/SimpleTriplets/Wrap.lean) | `wrap_prime` |
| `lem:mark` | [Wrap](../lean/SimpleTriplets/Wrap.lean) | `wrap_cost` |
| `lem:mark` | [Wrap](../lean/SimpleTriplets/Wrap.lean) | `exact_wrap` |
| `thm:reduce` | [Transfer](../lean/SimpleTriplets/Transfer.lean) | `prime_opt` |
| `thm:reduce` | [Transfer](../lean/SimpleTriplets/Transfer.lean) | `bounded_overhead` |
| `thm:reduce` | [Transfer](../lean/SimpleTriplets/Transfer.lean) | `exact_reduction` |
| `cor:threshold` | [Verified](../lean/SimpleTriplets/Verified.lean) | `threshold_of_double_bounds` |
| `cor:threshold` | [Transfer](../lean/SimpleTriplets/Transfer.lean) | `simultaneous_thresholds` |
| `lem:local` | [Local](../lean/SimpleTriplets/Local.lean) | `local_unique` |
| `thm:distance` | [Distance](../lean/SimpleTriplets/Distance.lean) | `internal_cost` |
| `thm:distance` | [Distance](../lean/SimpleTriplets/Distance.lean) | `prime_distance` |
| `thm:connected` | [Links](../lean/SimpleTriplets/Links.lean) | `prime_connected` |
| `thm:connected` | [Links](../lean/SimpleTriplets/Links.lean) | `common_flip` |

Lean proves the SN-set criterion, simplicity of every reduced witness, the local quartet mask calculation, the ambiguity bound and propagation of a common flip. The stacking, exact cost and threshold arguments use CostLaws and Optima for restricted hybridization, common clades, leaf insertion and the equality of minima. Section 2 justifies these hypotheses on paper. The recognition algorithm, runtime and sharpness family are paper results with executable tests.
