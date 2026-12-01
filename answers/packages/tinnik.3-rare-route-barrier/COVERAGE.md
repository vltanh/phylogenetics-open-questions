# Paper–Lean correspondence

The code uses `k=r-1`; leaf labels are `0=a, 1=b, 2=c, 3=x`, and `i+3=z_i`.
All weighted-tree edge lengths are integer multiples of `tau`. The quotient
`MTree.Display` removes only arbitrary left/right child ordering.

| Paper statement | Exact Lean declarations | Scope |
| --- | --- | --- |
| Theorem 1: actual binary graph and DAG | `Graph.arc_rank_increases`, `Graph.no_directed_return`, all `Graph.in_*` / `Graph.out_*` equalities, `Graph.arc_endpoints_injective`, `Graph.arcs_ne_opposite` | Concrete finite vertices/arcs, not an assumed network interface. |
| Theorem 1: counts and level | `Graph.vertex_count`, `Graph.arc_count`, `Graph.leaf_count`, `Graph.cyclomatic_count` | Exact formulas for every natural `k`. Reticulations are the `k+1` hybrid constructors. |
| Theorem 1: one blob and star tree of blobs | `Graph.core_connected`, `Graph.core_connected_after_deletion`, `Graph.bridge_iff_pendant` | Every core edge has a derived alternate path; precisely the pendant arcs are bridges. Contraction of this single core gives the star directly. |
| Equation (3): calendar realization | `Graph.arc_clock_decreases`, `Graph.root_clock_age`, `Graph.all_clock_ages_bounded`, `Graph.leaf_clock_age` | Literal integer ages; all directed durations positive. Choosing a rate to realize a positive coalescent length is elementary scalar interpretation. |
| Theorem 2: actual parent routing | `Graph.selectedParentArc_*`, `Graph.prefixExit_has_literal_trace`, `Graph.terminalExit_eq_zero_iff` | Trace follows the actual retained hybrid arcs. |
| Theorem 2: route masses | `sourceMass_continue`, `sourceMass_exit`, `sourceMass_total`, `sourceMass_zero`, `BitLaw.literal_exit_expectation`, `BitLaw.uniform_bit_pushforward` | Exact pushforward of all independent fair literal switches; no assumed routing law. |
| Theorem 2: weighted contraction | `Graph.pruneContract_formula`, `Graph.full_contraction_is_emittedRaw` | Actual selected-parent prune/suppress routine equals the explicit metric tree formula. |
| Theorem 2: common trees and rare distinction | `Graph.nonrare_literal_contractions_agree`, `Graph.rare_literal_contractions_distinct`, `MTree.emitted_ax`, `MTree.emitted_bx` | Common metric trees are equal after child-order quotient; rare trees have different cherries. |
| Theorem 3: arbitrary observation channel | `ladder_testing_bound` | Any common conditional decision function with values in `[0,1]`; average error under equal model priors. |
| Theorem 3: attained displayed-tree risk and `2^(r-1)` loci | `displayed_exact_risk`, `loci_lower_bound` | An explicit cherry decoder with fair tie break; independent locus routes. |
| Section 5 four-point table | `MTree.fourSums_rareA`, `MTree.fourSums_rareB`, `MTree.fourSums_C`, `MTree.fourSums_side`, `MTree.fourSums_literal` | Distances computed as weighted edge cuts of the actual contracted metric tree. |
| Theorem 4 quartet laws | `Quartet.metricCF_route`, `Quartet.routedCF_from_metric_tree`, `Quartet.routed_left`, `Quartet.routed_right`, `Quartet.p_coordinate_lower`, `Quartet.q_coordinate_lower`, `Quartet.laws_distinct` | The standard single-tree MSC quartet formula is applied to the derived split/internal length. The mixture, lower-coordinate bound and distinction are proved. |
| Theorem 5 affinity and product bounds | `Quartet.rho_bounds`, `Quartet.sample_bounds`, `Quartet.sample_bounds_explicit` | Finite normalized laws and independent products; optimal average testing error. |
| Theorem 5 necessary/sufficient loci | `Quartet.quartet_loci_lower`, `Quartet.sample_upper_exp`, `Quartet.sufficient_loci`, `Quartet.ladder_sufficient_loci` | Necessary bound at average error `1/8`; explicit logarithmic sufficient bound at arbitrary positive error target. |
| Practical likelihood decision | `Quartet.optimal_le_risk`, `Quartet.likelihood_exact`; `checks/quartet_test.py` | Larger-likelihood decision is proved optimal. Cancellation to the count comparison is elementary; independently checked across 21,360 count cells. |

## Background and process boundary

The paper uses the standard coalescent quartet formula
`v(t)=(1-2exp(-t)/3,exp(-t)/3,exp(-t)/3)` for a single species quartet.
It is the explicitly defined background kernel `Quartet.treeCF`; the package
proves which literal tree and internal length feed that kernel.

For the full NMSC interpretation, only `x` descends from the hybrid stack.
Before it exits, no coalescence can occur there. Conditional on its route, the
remaining coalescent runs on the displayed species tree. With the explicit
calendar schedule, common routes also agree on all population segments that
can contain multiple lineages. The possible subdivision difference below `U`
carries just one lineage and cannot alter the conditional genealogy law.
This model interpretation is given as a hand argument in the paper; there is
no hidden NMSC-identity axiom in Lean and no complete continuous-time process
implementation. The proved decision-channel result is exactly the finite
statement to which that argument applies.

These are complete **source-reviewed proof drafts**. Their compilation and
kernel verification remain pending. The mapping does not label an unexecuted
Lean build or Palomar comparison as successful.
