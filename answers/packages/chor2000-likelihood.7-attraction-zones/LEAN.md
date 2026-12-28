# Lean draft

This package pins Lean v4.37.0-rc1 and Mathlib commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Compilation and the Palomar Comparator are deferred.

The branch parameters are five real fidelities in the box. The four observed folded probabilities are both an internal-state sum and a moment formula. The chart homes in on the four likelihood coordinates and the retained imbalance parameter. The chart is used at positive h, and the barrier path extends its symmetric inverse continuously to h = 0 in the paper. The formal two-side partition and path connectedness combine with the barrier statement to give the two components. The branch gradient is expressed by applying the Fréchet derivative to coordinate vectors. The proof uses the Euclidean inner product for the update length estimate.

| Statement | Unfinished proof |
| --- | --- |
| folded_formula | Evaluate the four internal-state sums |
| exact_example | Rational evaluation of the source counts and strict tests |
| component_chart | Establish the inverse, feasible image, and continuity in both directions |
| maximizing_intervals | Concavity and the two connected components |
| exact_bottleneck | Path obstruction and attaining continuation through h = 0 |
| projected_attraction | Segment ascent, semialgebraic point convergence and constrained stationary characterization |
| moment_attraction | Contraction in the chart and the specified limiting point |

The Palomar Solution imports the current seven proof scaffolds. The source archive includes the manuscript, dependencies, declarations, and executable checks.
