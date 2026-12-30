# Proof map

The labels refer to the [manuscript](paper.tex). The [proof dependencies](paper_routes.tsv) list the results cited by each proof.

## Minimum deep coalescence with complete genes and incomplete taxon coverage

Lean proves the complete single-copy budget and graft inequalities, factor optimization, Bellman certificates and exponential sum bound. For arbitrary copy numbers it proves a simultaneous representative bound, the terminal offset, the mixed-subclade bound for all projections using one anchor, and the costs of induced leaves and joins. The Pareto and hardness results are published inputs. Assembly of the consensus, enumeration, runtime and Python correctness lie outside the formal proof.

Check domination before choosing the species tree, the singleton charge, a single anchor for all clades and the suppression of unary joins. Direct LCA tests include repeated labels and multiplicities of optima.

[Challenge](../lean/palomar/MdcKernel/Challenge.lean) · [Solution](../lean/palomar/MdcKernel/Solution.lean) · [Comparator](../lean/palomar/MdcKernel/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| lem:missing | [`MdcKernelChallenge.leaves_nonempty`](../lean/palomar/MdcKernel/Solution.lean#L73) |
| lem:missing | [`MdcKernelChallenge.clade_subset`](../lean/palomar/MdcKernel/Solution.lean#L78) |
| lem:missing | [`MdcKernelChallenge.clade_nonempty`](../lean/palomar/MdcKernel/Solution.lean#L91) |
| lem:missing | [`MdcKernelChallenge.root_mem_clades`](../lean/palomar/MdcKernel/Solution.lean#L104) |
| lem:missing | [`MdcKernelChallenge.disjoint_clades`](../lean/palomar/MdcKernel/Solution.lean#L107) |
| lem:missing | [`MdcKernelChallenge.root_not_child_clades`](../lean/palomar/MdcKernel/Solution.lean#L114) |
| lem:missing | [`MdcKernelChallenge.clades_card`](../lean/palomar/MdcKernel/Solution.lean#L126) |
| lem:missing | [`MdcKernelChallenge.lineages_of_subset`](../lean/palomar/MdcKernel/Solution.lean#L139) |
| lem:missing | [`MdcKernelChallenge.lineages_zero_iff`](../lean/palomar/MdcKernel/Solution.lean#L149) |
| lem:missing | [`MdcKernelChallenge.lineages_pos`](../lean/palomar/MdcKernel/Solution.lean#L162) |
| lem:missing | [`MdcKernelChallenge.lineages_one_clade`](../lean/palomar/MdcKernel/Solution.lean#L170) |
| lem:missing | [`MdcKernelChallenge.missing_clade_cost`](../lean/palomar/MdcKernel/Solution.lean#L201) |
| lem:missing | [`MdcKernelChallenge.missing_clades_le_dc`](../lean/palomar/MdcKernel/Solution.lean#L213) |
| lem:missing | [`MdcKernelChallenge.lineages_clade`](../lean/palomar/MdcKernel/Solution.lean#L230) |
| lem:missing | [`MdcKernelChallenge.dc_self`](../lean/palomar/MdcKernel/Solution.lean#L258) |
| lem:missing | [`MdcKernelChallenge.dc_zero_iff_clades`](../lean/palomar/MdcKernel/Solution.lean#L263) |
| thm:budget | [`MdcKernelChallenge.mem_common`](../lean/palomar/MdcKernel/Solution.lean#L288) |
| thm:budget | [`MdcKernelChallenge.consensus_cover`](../lean/palomar/MdcKernel/Solution.lean#L294) |
| thm:budget | [`MdcKernelChallenge.consensus_card_bound`](../lean/palomar/MdcKernel/Solution.lean#L309) |
| thm:budget | [`MdcKernelChallenge.deficit_le_total`](../lean/palomar/MdcKernel/Solution.lean#L323) |
| thm:budget | [`MdcKernelChallenge.total_congr_clades`](../lean/palomar/MdcKernel/Solution.lean#L340) |
| thm:budget | [`MdcKernelChallenge.many_genes_input`](../lean/palomar/MdcKernel/Solution.lean#L345) |
| thm:budget | [`MdcKernelChallenge.input_scan_iff`](../lean/palomar/MdcKernel/Solution.lean#L368) |
| lem:graft | [`MdcKernelChallenge.factor_count_le_deficit`](../lean/palomar/MdcKernel/Solution.lean#L381) |
| lem:graft | [`MdcKernelChallenge.reduced_taxa_le_three_deficit`](../lean/palomar/MdcKernel/Solution.lean#L392) |
| lem:graft | [`MdcKernelChallenge.maximum_factor_size`](../lean/palomar/MdcKernel/Solution.lean#L403) |
| thm:kernel | [`MdcKernelChallenge.kernel_size_bounds`](../lean/palomar/MdcKernel/Solution.lean#L411) |
| lem:graft | [`MdcKernelChallenge.Shape.count_identity`](../lean/palomar/MdcKernel/Solution.lean#L459) |
| lem:graft | [`MdcKernelChallenge.Shape.cluster_deficit_identity`](../lean/palomar/MdcKernel/Solution.lean#L477) |
| lem:graft | [`MdcKernelChallenge.Shape.factor_taxa_bound`](../lean/palomar/MdcKernel/Solution.lean#L483) |
| lem:graft | [`MdcKernelChallenge.Shape.factor_count_bound`](../lean/palomar/MdcKernel/Solution.lean#L498) |
| lem:graft | [`MdcKernelChallenge.consensus_shape_deficit`](../lean/palomar/MdcKernel/Solution.lean#L519) |
| thm:kernel | [`MdcKernelChallenge.consensus_kernel_size`](../lean/palomar/MdcKernel/Solution.lean#L528) |
| lem:graft | [`MdcKernelChallenge.lineages_node_left`](../lean/palomar/MdcKernel/Solution.lean#L544) |
| lem:graft | [`MdcKernelChallenge.lineages_node_right`](../lean/palomar/MdcKernel/Solution.lean#L558) |
| lem:graft | [`MdcKernelChallenge.dc_species_node`](../lean/palomar/MdcKernel/Solution.lean#L572) |
| lem:graft | [`MdcKernelChallenge.dc_graft`](../lean/palomar/MdcKernel/Solution.lean#L582) |
| lem:graft | [`MdcKernelChallenge.total_graft`](../lean/palomar/MdcKernel/Solution.lean#L603) |
| thm:kernel | [`MdcKernelChallenge.product_optimum`](../lean/palomar/MdcKernel/Solution.lean#L616) |
| thm:kernel | [`MdcKernelChallenge.product_optimal_iff`](../lean/palomar/MdcKernel/Solution.lean#L628) |
| thm:dp | [`MdcKernelChallenge.total_eq_treeWeight`](../lean/palomar/MdcKernel/Solution.lean#L657) |
| thm:dp | [`MdcKernelChallenge.treeWeight_node`](../lean/palomar/MdcKernel/Solution.lean#L662) |
| thm:dp | [`MdcKernelChallenge.bellman_lower_bound`](../lean/palomar/MdcKernel/Solution.lean#L678) |
| thm:dp | [`MdcKernelChallenge.bellman_mdc_certificate`](../lean/palomar/MdcKernel/Solution.lean#L698) |
| thm:dp | [`MdcKernelChallenge.split_assignment_count`](../lean/palomar/MdcKernel/Solution.lean#L712) |
| lem:triple | [`MdcKernelChallenge.triplet_dc_table`](../lean/palomar/MdcKernel/Solution.lean#L725) |
| lem:anchor | [`MdcKernelChallenge.restriction_spec`](../lean/palomar/MdcKernel/Solution.lean#L744) |
| lem:anchor | [`MdcKernelChallenge.clade_laminar`](../lean/palomar/MdcKernel/Solution.lean#L802) |
| lem:anchor | [`MdcKernelChallenge.mixed_budget`](../lean/palomar/MdcKernel/Solution.lean#L827) |
| lem:anchor | [`MdcKernelChallenge.anchor_frontier`](../lean/palomar/MdcKernel/Solution.lean#L856) |
| thm:anchor | [`MdcKernelChallenge.anchor_average`](../lean/palomar/MdcKernel/Solution.lean#L866) |
| thm:anchor | [`MdcKernelChallenge.induced_join`](../lean/palomar/MdcKernel/Solution.lean#L878) |
| lem:rep | [`MdcKernelChallenge.singleton_clade`](../lean/palomar/MdcKernel/Solution.lean#L911) |
| lem:rep | [`MdcKernelChallenge.representative_exists`](../lean/palomar/MdcKernel/Solution.lean#L923) |
| lem:rep | [`MdcKernelChallenge.representative_cost`](../lean/palomar/MdcKernel/Solution.lean#L990) |
| thm:anchor | [`MdcKernelChallenge.multicopy_frontier`](../lean/palomar/MdcKernel/Solution.lean#L1017) |
| thm:anchor | [`MdcKernelChallenge.induced_leaf`](../lean/palomar/MdcKernel/Solution.lean#L1035) |
| thm:anchor | [`MdcKernelChallenge.profile_frontiers`](../lean/palomar/MdcKernel/Solution.lean#L1043) |
| thm:dp | [`MdcKernelChallenge.factor_power_sum`](../lean/palomar/MdcKernel/Solution.lean#L1073) |
