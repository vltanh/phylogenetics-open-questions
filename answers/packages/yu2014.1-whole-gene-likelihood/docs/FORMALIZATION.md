# Proof map

The [numbered statements](paper.pdf) use the [shared definitions](../lean/WholeGeneML/Common.lean). The [Challenge](../lean/palomar/WholeGeneML/Challenge.lean) imports only definitions. Each [Solution](../lean/palomar/WholeGeneML/Solution.lean) target in `WholeGeneML` uses the corresponding theorem of `WholeGeneML.Proof`. See the [theorem table](theorem-map.tsv), [proof references](paper_routes.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `lem:merger` | [Mergers](../lean/WholeGeneML/Mergers.lean) | `merger_count` | Each possible first pair gives a smaller nonempty forest and a strictly lower rate. |
| `lem:fuel` | [Mergers](../lean/WholeGeneML/Mergers.lean) | `integral_depth` | Extra recursion beyond the maximum number of mergers leaves both integrals unchanged. |
| `lem:draw` | [Blend](../lean/WholeGeneML/Blend.lean) | `draw_value` | Repeated draws evaluate the homogeneous Bernstein form on the unit line. |
| `lem:elevate` | [Blend](../lean/WholeGeneML/Blend.lean) | `elevate` | Padding a degree by any number of degree elevations leaves its value unchanged. |
| `thm:bernstein` | [Integrate](../lean/WholeGeneML/Integrate.lean) | `integrate` | The first-event integral appends the no-event coefficient to a lower-degree Bernstein curve. |
| `thm:root` | [Transfer](../lean/WholeGeneML/Transfer.lean) | `root_value` | In the ancestral population the waiting-time integral gives a uniform choice of first pair. |
| `thm:edge` | [Transfer](../lean/WholeGeneML/Transfer.lean) | `edge_value` | The continuation on a finite population is a positive Bernstein curve of degree the entrance rate. |
| `lem:physical` | [Traverse](../lean/WholeGeneML/Traverse.lean) | `physical` | Positive branch coordinates on the unit cube encode nonnegative times and probabilities. |
| `lem:route` | [Traverse](../lean/WholeGeneML/Traverse.lean) | `route_value` | A draw gate for each entering lineage implements independent routing at a reticulation. |
| `lem:send` | [Traverse](../lean/WholeGeneML/Traverse.lean) | `send_value` | The edge circuit acts on the continuation after appending the exit forest at its parent. |
| `lem:step` | [Traverse](../lean/WholeGeneML/Traverse.lean) | `step_value` | Sending all lists in one shared state preserves the full distribution of arrivals. |
| `thm:single` | [Traverse](../lean/WholeGeneML/Traverse.lean) | `topology_value` | The positive circuit evaluates the coalescent likelihood of an entire labelled gene topology. |
| `thm:joint` | [Traverse](../lean/WholeGeneML/Traverse.lean) | `whole_value` | The circuit for independent loci averages gene trees within each locus before multiplying. |
| `lem:drawdepth` | [Depth](../lean/WholeGeneML/Depth.lean) | `draw_depth` | A degree-d draw uses at most d extra tosses on a circuit path. |
| `thm:depth` | [Depth](../lean/WholeGeneML/Depth.lean) | `topology_depth` | A uniform depth allowance per locus depends on sample size and network size. |
| `lem:budget` | [Grid](../lean/WholeGeneML/Grid.lean) | `joint_depth` | Within-locus averaging takes a maximum depth and independent loci add their depths. |
| `lem:positive` | [Grid](../lean/WholeGeneML/Grid.lean) | `retention` | Coordinatewise retention of both draw probabilities propagates multiplicatively through a circuit. |
| `lem:round` | [Grid](../lean/WholeGeneML/Grid.lean) | `rounding` | The interior grid simultaneously retains a common fraction of each success and failure probability. |
| `thm:global` | [Grid](../lean/WholeGeneML/Grid.lean) | `global_grid` | A valid finite grid maximizer retains a known fraction of every candidate's exact likelihood. |
| `cor:log` | [Grid](../lean/WholeGeneML/Grid.lean) | `log_grid` | The log-likelihood loss is at most the candidate's depth allowance divided by the grid parameter. |
| `lem:envelope` | [Envelope](../lean/WholeGeneML/Envelope.lean) | `box` | Optimizing each occurrence of a draw separately bounds a box of shared parameters. |
| `thm:prune` | [Envelope](../lean/WholeGeneML/Envelope.lean) | `exclusion` | An incumbent above the envelope rules out the whole covered region of a candidate. |
| `lem:counts` | [Signal](../lean/WholeGeneML/Signal.lean) | `signal_counts` | The circuit signal is a linear combination of the unnormalized success and failure counts. |
| `thm:tangent` | [Tangent](../lean/WholeGeneML/Tangent.lean) | `gain_lower` | The circuit's expected complete-data log ratio gives a lower bound on its likelihood change. |
| `thm:ascent` | [EM](../lean/WholeGeneML/EM.lean) | `ascent` | One simultaneous damped update stays interior and gives an explicit likelihood improvement. |
| `cor:step` | [EM](../lean/WholeGeneML/EM.lean) | `strict_step` | A changed update strictly improves the joint likelihood on the same topology. |
| `thm:reverse` | [Reverse](../lean/WholeGeneML/Reverse.lean) | `pullback` | A reverse pass preserves the sensitivity pairing for any tape, including shared registers. |
| `thm:sweep` | [Reverse](../lean/WholeGeneML/Reverse.lean) | `all_counts` | Forward evaluation and one reverse pass give the likelihood and both counts for every coordinate. |
| `lem:history` | [Expansion](../lean/WholeGeneML/Expansion.lean) | `history_value` | Within an event order the density of a compatible history is an exponential times a routing circuit. |
| `thm:dated` | [Expansion](../lean/WholeGeneML/Expansion.lean) | `dated_value` | The whole dated likelihood expands into positive exponential terms even with several gene trees per locus. |
| `lem:boxes` | [Corners](../lean/WholeGeneML/Corners.lean) | `corner_weights` | Independent random choices of a slot realize any feasible duration array as a convex combination of corners. |
| `thm:corner` | [Corners](../lean/WholeGeneML/Corners.lean) | `dated_corner` | One age corner weakly dominates each feasible dated fit in a fixed order cell. |
| `thm:datefit` | [DatedFit](../lean/WholeGeneML/DatedFit.lean) | `dated_fit` | A corner and an interior inheritance grid control the dated likelihood even at an open age boundary. |
| `lem:datedcost` | [Costs](../lean/WholeGeneML/Costs.lean) | `dated_cost` | The dated loss allowances are bounded by sums of within-locus maxima. |
| `cor:implementation` | [Costs](../lean/WholeGeneML/Costs.lean) | `local_fit` | A dated fit with a multiplicative guarantee can use only per-locus cost calculations. |

The [population model](../lean/WholeGeneML/Coalescent.lean) uses clades of labelled trees and a rate-one exponential clock for each pair. `integral_depth` permits a finite recursion without a truncation assumption. The [network](../lean/WholeGeneML/Network.lean) has increasing parent indices. Its terminal function tests the full clade set. All coordinate labels, including unused array slots, are supplied by the design.

For a [dated order](../lean/WholeGeneML/Dates.lean), each observation supplies the compatible histories of each alternative tree. The proofs operate on these records, including the distribution of active lineage counts over populations and the actual parent draws. They cover the cell formula on its closure and perturbations into strict orders. The [executable checks](REPORT.md) exercise generation of histories from raw mergers and a network. Resource costs and the Python implementation are outside the formalization.
