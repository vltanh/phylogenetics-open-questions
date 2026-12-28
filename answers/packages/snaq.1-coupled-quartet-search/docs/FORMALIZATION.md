# Formalization map

[Manuscript](paper.pdf) · [Source](paper.tex) · [Statement table](theorem-map.tsv) · [Proof references](paper_routes.tsv) · [Scope](REPORT.md)

The [statement table](theorem-map.tsv) links each manuscript result to its proof declaration and Comparator name. [Statements](../lean/CoupledQuartets/Statements.lean) imports the mathematical vocabulary for the challenge. [Solution](../lean/palomar/CoupledQuartets/Solution.lean) imports the proof library separately.

## First merger and displayed trees

[Defs](../lean/CoupledQuartets/Defs.lean) represents the DAG by parent slots on `Fin v` with strict descent away from the root. Validity imposes survival bounds and probability weights. At a one-parent vertex a duplicate slot has weight zero. The root has unused dummy slots. A state gives the location of each of four labelled lineages. Resolution indices increase in the order 12|34, 13|24, 14|23. [HistoryModel](../lean/CoupledQuartets/HistoryModel.lean) defines the finite joint law of first pair and conditional mark. [Model](../lean/CoupledQuartets/Model.lean) records the branching condition for independent inheritance.

| Paper | Proof modules | Argument |
| --- | --- | --- |
| `thm:eval` | [Schedule](../lean/CoupledQuartets/Schedule.lean), [Allocation](../lean/CoupledQuartets/Allocation.lean), [FirstHit](../lean/CoupledQuartets/FirstHit.lean) | `latest_decreases` and `fuel_stable` yield `cf_recursion`. `allocation_total` and `total_hit` yield a probability triple. `shared_state_count` counts the ordered tuples. |
| `thm:eval` | [Order](../lean/CoupledQuartets/Order.lean), [Histories](../lean/CoupledQuartets/Histories.lean), [Polynomial](../lean/CoupledQuartets/Polynomial.lean) | `disjoint_pairs` handles the case when both arcs have hits. `merge_projection` sums conditional marks, and `history_law` projects the pair law. `answer_eval` evaluates the explicit rational polynomial. |
| `thm:displayed` | [Ancestry](../lean/CoupledQuartets/Ancestry.lean), [Switching](../lean/CoupledQuartets/Switching.lean) | `switch_single` conditions by swapping a switch slot with a fresh choice. `switch_pair` finds the unique pair with the greatest shared ancestor index at a meeting. |
| `thm:displayed` | [Arrivals](../lean/CoupledQuartets/Arrivals.lean), [Coalescing](../lean/CoupledQuartets/Coalescing.lean), [Displayed](../lean/CoupledQuartets/Displayed.lean) | `Arrivals.next` maintains distinct arrival tags. The positive child-arc bound forces a singleton or a pair at a nonroot maximum. `forced_value` gives the meeting split at zero survival. `switch_recovers` applies the decreasing-index induction. |

## Coupled images and count tables

[Model](../lean/CoupledQuartets/Model.lean) evaluates all rows at one parameter vector. `capacity p c a` means each count is at most the corresponding probability times the same scalar. [JointModel](../lean/CoupledQuartets/JointModel.lean) models deterministic resolution observations on a finite outcome space. The definition of `jointLaw` includes a single probability vector that induces all rows.

| Paper | Proof modules | Argument |
| --- | --- | --- |
| `lem:maximum` | [Polynomial](../lean/CoupledQuartets/Polynomial.lean), [Affinity](../lean/CoupledQuartets/Affinity.lean) | Continuous maps give compact valid images and attainment of the supremum. |
| `lem:affinity` | [Bound](../lean/CoupledQuartets/Bound.lean) | `coordinate_bound` handles a zero denominator using capacity. The product estimate gives strict exclusion at the competitor's maximum. |
| `lem:round` | [Affinity](../lean/CoupledQuartets/Affinity.lean), [Bound](../lean/CoupledQuartets/Bound.lean) | `clip_row` realizes a prescribed total within floor capacities. `finite_witness` uses the score estimate. |
| `thm:panel` | [Profile](../lean/CoupledQuartets/Profile.lean) | Maximize affinity to give `exclusion_margin`. Counts with equal positive totals test inclusion, then equality. Inclusion itself implies score order for all counts. |
| `thm:joint` | [Joint](../lean/CoupledQuartets/Joint.lean) | Round one joint law on the outcome space. `joint_rounding` bounds its readout counts. The margin separates a missing table using data shared across rows. |
| `thm:decision` | [Panel](../lean/CoupledQuartets/Panel.lean) | `identify_maximizers` relates each maximizing label to membership at an optimal point. `winner_exists` takes a finite nonempty panel. |
| `thm:consistent` | [Profile](../lean/CoupledQuartets/Profile.lean), [Panel](../lean/CoupledQuartets/Panel.lean) | `empirical_selection` applies the margin to converging supported frequencies. `panel_selection` excludes all labels missing the true table. |

## Continuous optimization

[BoxModel](../lean/CoupledQuartets/BoxModel.lean) separates the parameter vector supplying routing and survival from the vector supplying merger factors. The cube includes unnormalized weight vectors.

| Paper | Proof modules | Argument |
| --- | --- | --- |
| `lem:interval` | [Envelope](../lean/CoupledQuartets/Envelope.lean) | `envelope_monotone` and `envelope_diagonal` enclose the actual CF entries. Nonnegativity permits taking score products. |
| `thm:certificate` | [Certificate](../lean/CoupledQuartets/Certificate.lean) | `bound_continuous` and compactness imply uniform convergence of the enclosure width. `search_certificate` uses a domain cover and a feasible score witness to enclose the true maximum. |
