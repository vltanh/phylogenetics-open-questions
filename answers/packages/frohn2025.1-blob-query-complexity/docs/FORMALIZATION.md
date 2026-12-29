# Statement and proof map

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Comparator statements](../lean/palomar/BlobQueries/Challenge.lean) · [Verification](../VERIFICATION.md)

## Graph model and oracle

A [network](../lean/BlobQueries/GraphDefs.lean) is a finite rooted acyclic directed graph with labelled terminal leaves. Its rank increases along arcs. Every nonroot vertex has a parent. The leaves have distinct positions and unique parents. Outdegree is at most two and a branching node has at most one parent. Unary vertices and vertices outside the ancestry of the selected leaves are allowed. An arc is active if its child can reach a selected leaf.

`Model.Split` requires exactly one active arc between the colours of a vertex partition inducing the specified bipartition of the taxa. `Model.Common` requires a separating edge in every switching. The proof of their equivalence works on the raw directed graph. The [canonical oracle](../lean/BlobQueries/OracleDefs.lean) uses the split predicate on a four-taxon restriction. The proof of `network_queries` supplies the truth conditions for that oracle. The theorem `recover_network` accepts any oracle satisfying those truth conditions.

The lower bound quantifies over exact deterministic decision trees correct for every network and honest oracle on the [column vertex type](../lean/BlobQueries/AdversaryDefs.lean). The witness networks use the same vertex type for every pair and permit unused positions. The manuscript explains the suppression of unused positions and unary vertices, and the correspondence between the rooted formulation and binary semi-directed networks.

## Algorithm and running time

A [tree](../lean/BlobQueries/ConsensusDefs.lean) is given by its compatible oriented splits. The main insertion program asks only for local unanimity on quartets and reconstructs the exact intersection of the tree split systems. It works for arbitrary nonempty families, including all switchings. The [policy](../lean/BlobQueries/SchedulerDefs.lean) orders branches and chooses representatives. Time for list operations in Lean is outside the query count. The linear work per insertion is an adjacency argument in the paper, implemented in [scan.py](../checks/scan.py).

The separate [centroid program](../lean/BlobQueries/Counted.lean) is analyzed with local correctness, size contraction, valid preparation and edge-balance hypotheses. Its expansion follows a plan of tests on outgoing edges. The formal count uses the actual queries and returned contraction lists. The manuscript justifies the geometric interpretation. The main reconstruction uses neither the plan nor the centroid hypotheses.

## Concordance factors

The [CF decoder](../lean/BlobQueries/CFDecoder.lean) singles out an unequal coordinate precisely when the remaining coordinates form the only equal pair. Identification of this decoder with the graph oracle uses the generic standard network multispecies coalescent result in [TINNiK, Definition 6 and Theorem 1](https://doi.org/10.1186/s13015-024-00266-2). Lean uses this identification as a hypothesis. The [B-table calculation](../lean/BlobQueries/Table.lean) tests entries on the global tree. The time analysis for listing the table is in the paper.

For the [estimator](../lean/BlobQueries/Sample.lean), observations in each quartet coordinate are bounded in the unit interval, have the stated common mean and are independent across loci. The guarded result requires these conditions only on the exact trace. It allows dependence between quartets and between coordinates. The numerical sample-size rule follows in the paper by solving the failure bound. The result concerns true gene-tree observations or the specified unbiased measurements.

## Declarations

The map gives the short target names in `BlobQueriesChallenge`. The [machine-readable table](theorem-map.tsv) gives fully qualified library and Comparator names.

| Paper label | Comparator theorem | Lean source | Interpretation |
| --- | --- | --- | --- |
| `lem:barrier` | `barrier_of_meet` | [Barrier](../lean/BlobQueries/Barrier.lean) | A common vertex blocks all routes when every pair of routes meets. |
| `lem:splice` | `arms_meet` | [Disjoint](../lean/BlobQueries/Disjoint.lean) | Separation in every switching rules out treks disjoint on corresponding arms. |
| `lem:control` | `common_controls` | [Disjoint](../lean/BlobQueries/Disjoint.lean) | Common switching splits force a vertex on one side of every trek. |
| `lem:entry` | `controls_split` | [Entry](../lean/BlobQueries/Entry.lean) | One side has a single entering arc on the ancestor graph. |
| `thm:bridge` | `split_iff_common` | [Entry](../lean/BlobQueries/Entry.lean) | The bridge splits are exactly the common splits of the displayed trees. |
| `lem:anchors` | `cut_iff_anchors` | [Consensus](../lean/BlobQueries/Consensus.lean) | One anchor on each side suffices to recognize a common split. |
| `lem:hierarchy` | `branches_fan` | [Hierarchy](../lean/BlobQueries/Hierarchy.lean) | The maximal child clusters and the parent side partition the old leaves. |
| `lem:hierarchy` | `cut_as_branch` | [Hierarchy](../lean/BlobQueries/Hierarchy.lean) | Every side with at least two leaves faces a branch of an internal vertex. |
| `lem:hierarchy` | `degree_budget` | [Hierarchy](../lean/BlobQueries/Hierarchy.lean) | The total excess degree is bounded by the leaf count minus two. |
| `lem:probe` | `fan_test_iff` | [Fan](../lean/BlobQueries/Fan.lean) | Representatives in one fan test an extension of a split. |
| `lem:vote` | `winner_spec` | [Probe](../lean/BlobQueries/Probe.lean) | The final vote and its witnesses certify the branch and the query bound. |
| `lem:assemble` | `addLeaf_spec` | [Assemble](../lean/BlobQueries/Assemble.lean) | All incident votes reconstruct the extended consensus with valid requests. |
| `thm:family` | `reconstruct_spec` | [Reconstruct](../lean/BlobQueries/Reconstruct.lean) | The adaptive execution recovers a common split system within the integer budget. |
| `thm:network` | `recover_network` | [Network](../lean/BlobQueries/Network.lean) | An honest quarnet oracle recovers the oriented bridge splits. |
| `thm:network` | `network_queries` | [Oracle](../lean/BlobQueries/Oracle.lean) | The canonical ancestor-graph oracle gives the reduced split system within the quadratic cap. |
| `lem:update` | `other_branch_stays` | [Fan](../lean/BlobQueries/Fan.lean) | An arrow at one vertex forces persistence of the other incident sides. |
| `lem:replay` | `evalOracle_replay` | [TraceReplay](../lean/BlobQueries/TraceReplay.lean) | Agreement along the fixed reference trace implies identical runs. |
| `lem:replay` | `oracle_failure_mass_le_product` | [WeightedReplay](../lean/BlobQueries/WeightedReplay.lean) | A weighted union bound on the reference trace permits dependent estimates. |
| `lem:cover` | `pair_cover_bound` | [LowerBound](../lean/BlobQueries/LowerBound.lean) | Each counterexample forces its pair to occur in the reference trace. |
| `thm:lower` | `lower_network` | [Necessary](../lean/BlobQueries/Necessary.lean) | A binary network family forces at least one request per twelve ordered pairs. |
| `lem:tournament` | `tournament_certificate` | [Tournament](../lean/BlobQueries/Tournament.lean) | A responsive target survives elimination into a list of length at most two. |
| `lem:tournament` | `responsive_of_cut` | [Compression](../lean/BlobQueries/Compression.lean) | A cyclic split oracle satisfies the response rule on a persistent branch. |
| `lem:tournament` | `programTournament_execution` | [Counted](../lean/BlobQueries/Counted.lean) | The query program realizes the elimination list and its exact request count. |
| `lem:compression` | `compressed_test_iff` | [Compression](../lean/BlobQueries/Compression.lean) | Automatic tests and representative substitution preserve a fixed-side test. |
| `lem:compression` | `quartetSideTests_length` | [Counted](../lean/BlobQueries/Counted.lean) | The two side lists have total length equal to the old leaf count minus two. |
| `lem:compression` | `quartetSideTests_valid` | [Counted](../lean/BlobQueries/Counted.lean) | Each fixed-side request uses distinct taxa. |
| `lem:contraction` | `compressed_size_contraction` | [Compression](../lean/BlobQueries/Compression.lean) | Halving followed by one boundary representative contracts a continuing search. |
| `thm:linear` | `compressed_localStep_sound` | [Linear](../lean/BlobQueries/Linear.lean) | The branch contracts certify a local search step. |
| `thm:linear` | `linear_search` | [Linear](../lean/BlobQueries/Linear.lean) | The geometric size potential bounds the branch search. |
| `thm:linear` | `counted_linear_search` | [Counted](../lean/BlobQueries/Counted.lean) | The branch search issues at most twelve requests per unit of initial size. |
| `lem:expansion` | `programExpansion_budget` | [Expansion](../lean/BlobQueries/Expansion.lean) | A failed expansion test pays for the child visit. |
| `lem:ledger` | `ledger_conservation` | [Amortization](../lean/BlobQueries/Amortization.lean) | Edge balance bounds the total length of contraction lists. |
| `thm:accounting` | `quadratic_reconstruction_budget` | [Linear](../lean/BlobQueries/Linear.lean) | The search and expansion budgets sum to a quadratic bound on a balanced ledger. |
| `thm:accounting` | `reconstruction_potential` | [Expansion](../lean/BlobQueries/Expansion.lean) | A linear edge potential bounds the adaptive trace on the actual returned states. |
| `thm:accounting` | `concrete_reconstruction_budget` | [Expansion](../lean/BlobQueries/Expansion.lean) | Counted search, weak expansion and edge balance give the full centroid budget. |
| `lem:pattern` | `pattern` | [Inference](../lean/BlobQueries/Inference.lean) | A strict equality pair identifies its exceptional coordinate. |
| `lem:point` | `four_point` | [Table](../lean/BlobQueries/Table.lean) | The equal four-point sums characterize unresolved global quartets. |
| `cor:cf` | `exact_table` | [Table](../lean/BlobQueries/Table.lean) | The recovered consensus gives every entry of the global B table. |
| `lem:margin` | `thresholdCF_quarter_margin` | [CFDecoder](../lean/BlobQueries/CFDecoder.lean) | Coordinate errors below one quarter of the gap preserve the strict-cut pattern. |
| `lem:margin` | `cf_program_replay` | [CFDecoder](../lean/BlobQueries/CFDecoder.lean) | Reference-trace accuracy preserves the complete concordance-factor execution. |
| `lem:cap` | `limitProgram_queries` | [Capped](../lean/BlobQueries/Capped.lean) | Every capped execution respects its request limit. |
| `lem:cap` | `limitProgram_exact` | [Capped](../lean/BlobQueries/Capped.lean) | A sufficient cap preserves both the outcome and the full trace. |
| `lem:cap` | `limitProgram_error_on_reference_trace` | [Capped](../lean/BlobQueries/Capped.lean) | Wrong outcomes and cap failures require an error on the reference trace. |
| `lem:cap` | `guard_bounds` | [Inference](../lean/BlobQueries/Inference.lean) | Guarded executions issue only valid requests and stay within budget. |
| `lem:cap` | `guard_exact` | [Inference](../lean/BlobQueries/Inference.lean) | The guard preserves an execution with distinct labels and sufficient budget. |
| `lem:cap` | `exactCF_tree` | [Inference](../lean/BlobQueries/Inference.lean) | The exact strict-cut trace gives a successful guarded result. |
| `lem:tail` | `bounded_average_two_sided` | [Concentration](../lean/BlobQueries/Concentration.lean) | Independent bounded variables satisfy a two-sided Hoeffding bound. |
| `lem:tail` | `cf_uniform_concentration` | [Concentration](../lean/BlobQueries/Concentration.lean) | The union bound applies to all coordinates of a fixed query family. |
| `thm:generic` | `cf_reconstruction_failure_bound` | [StatisticalReconstruction](../lean/BlobQueries/StatisticalReconstruction.lean) | The reference trace suffices for the failure bound of an adaptive program. |
| `thm:generic` | `cf_reconstruction_quadratic_failure_bound` | [StatisticalReconstruction](../lean/BlobQueries/StatisticalReconstruction.lean) | A quadratic reference-trace premise yields the centroid coefficient. |
| `thm:generic` | `cf_capped_reconstruction_bound` | [StatisticalReconstruction](../lean/BlobQueries/StatisticalReconstruction.lean) | The centroid cap controls exhaustion and an incorrect output together. |
| `thm:statistics` | `sample_bound` | [Sample](../lean/BlobQueries/Sample.lean) | Trace-local sampling hypotheses suffice for the guarded estimator. |
| `thm:statistics` | `empirical_tree` | [Sample](../lean/BlobQueries/Sample.lean) | The empirical consensus estimator has a deterministic cap and finite-sample guarantee. |
| `thm:statistics` | `empirical_network` | [Biological](../lean/BlobQueries/Biological.lean) | The empirical result is compared with the actual ancestor-graph bridge splits. |
| `cor:consistent` | `consistent` | [Sample](../lean/BlobQueries/Sample.lean) | A vanishing threshold gives consistency without a known gap. |
