# Statement and proof map

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Comparator statements](../lean/palomar/AnomalyScore/Challenge.lean) · [Verification](../SUBMISSION.md)

## Network and statistical model

The [ECToBlob dependency](https://github.com/formal-phylogenetics/lean4-ectoblob/tree/55dc16f1a3d24d1ed8e2681a8537809c21b648ef) supplies the mathematical line-test procedure. Its `consistency_line` takes a valid resolution as input. The [combined theorem](../lean/AnomalyScore/Pipeline.lean) uses an event over all admissible resolutions and options. The same sample can determine both the starting tree and the tests. No inference about conditional test sizes after selection is needed.

The [network theorem](../lean/AnomalyScore/Coalescent.lean) uses the binary NMSC law `nmscBinaryDist`, its quartet marginal identity `displayCF_nmscBinaryDist`, positive CFs and cut exchangeability. At a fixed inheritance correlation the theorem assumes the forward and converse line conditions. For independent inheritance, `cutLine_nmsc` supplies those conditions generically for vertices of degree at most three in nontrivial blobs. The exceptional set has measure zero in the parameter measure of Section 5.1 of [Rhodes et al.](https://doi.org/10.64898/2026.05.28.728501), including the atoms at zero hybrid length.

## Algorithms and objectives

The [integer implementation](../lean/AnomalyScore/IntegerDefs.lean) tests a pair of counts against one third of the total. Its [proof](../lean/AnomalyScore/Integer.lean) identifies its output with the empirical centered-square rule. The [split scan](../lean/AnomalyScore/StartDefs.lean) tests the candidate sets directly. The paper gives the cubic running time for the [prefix sweep](../checks/anchor.py). The exact line filter in `fit` applies to population CFs. The sample estimator `estimate` passes the score-only start to the statistical line procedure.

The [metric score](../lean/AnomalyScore/Defs.lean) sums over ordered embeddings with factorial normalization. The four-point representation and the passage to unordered entries by permutation counting are interpretations in the paper. The [global optimization](../lean/AnomalyScore/ObjectiveDefs.lean) and consistency statements use split families directly, including unresolved candidates compared with every binary tree. The count identities describe the ordered-pair kernel and its independent Bernoulli expectation. The paper uses linearity of expectation to interpret their average.

## Declarations

The target names are in `AnomalyScoreChallenge`. The [machine-readable map](theorem-map.tsv) includes the fully qualified library and Comparator names.

| Paper label | Comparator theorem | Lean source | Interpretation |
| --- | --- | --- | --- |
| `lem:gap` | `centered_square_gap` | [Algebra](../lean/AnomalyScore/Algebra.lean) | The cut advantage is three times the square of the CF gap. |
| `lem:gap` | `centered_square_universal` | [Algebra](../lean/AnomalyScore/Algebra.lean) | Every positive cut CF with distinct entries has a strict score preference. |
| `thm:unique` | `quadratic_characterization` | [Algebra](../lean/AnomalyScore/Algebra.lean) | The sign condition characterizes quadratics up to scaling and translation. |
| `lem:side` | `winning_sides` | [Signal](../lean/AnomalyScore/Signal.lean) | A strict winner has both alternatives on the same open side of one third. |
| `lem:side` | `winning_iff` | [Signal](../lean/AnomalyScore/Signal.lean) | The scalar rule applies to normalized quartet tables. |
| `lem:strict` | `strict_cut` | [Signal](../lean/AnomalyScore/Signal.lean) | Nonuniformity on a cut line separates the distinguished entry. |
| `lem:strict` | `induced_winner` | [Signal](../lean/AnomalyScore/Signal.lean) | The generic line conditions give a strict score winner on each induced cut. |
| `lem:rank` | `candidate_eq` | [Cluster](../lean/AnomalyScore/Cluster.lean) | The win-count threshold recovers a passing cluster from any member. |
| `lem:rank` | `mem_clusters` | [Cluster](../lean/AnomalyScore/Cluster.lean) | The finite candidate pool contains every passing set. |
| `lem:tree` | `clusters_tree` | [Cluster](../lean/AnomalyScore/Cluster.lean) | Exclusivity of the votes makes the accepted clusters laminar. |
| `lem:tree` | `scan_tree` | [Cluster](../lean/AnomalyScore/Cluster.lean) | The reconstructed split system is an unrooted tree. |
| `thm:start` | `scan_resolves` | [Voting](../lean/AnomalyScore/Voting.lean) | Correct classifications on the target tree's displayed quartets suffice. |
| `thm:start` | `start_resolves` | [Voting](../lean/AnomalyScore/Voting.lean) | Centered scores supply a starting resolution from a fixed root taxon. |
| `lem:binary` | `binary_extension` | [Voting](../lean/AnomalyScore/Voting.lean) | Each unrooted tree admits a binary refinement. |
| `lem:counts` | `count_start_eq` | [Integer](../lean/AnomalyScore/Integer.lean) | The integer count program agrees with reconstruction using frequencies. |
| `thm:exact` | `exact_scan` | [Exact](../lean/AnomalyScore/Exact.lean) | Recognition of induced cut splits reconstructs the exact tree of blobs. |
| `thm:exact` | `fit_eq` | [Exact](../lean/AnomalyScore/Exact.lean) | The cut-line and strict-winner test gives exact reconstruction. |
| `lem:graft` | `graft_isTreeMetric` | [Metric](../lean/AnomalyScore/Metric.lean) | The distance graft preserves a resolved tree metric. |
| `thm:average` | `graft_sum_identity` | [Graft](../lean/AnomalyScore/Graft.lean) | Averaging all grafts gives the exact crossing deficit. |
| `thm:average` | `exists_graft_ge_gain` | [Graft](../lean/AnomalyScore/Graft.lean) | Some pair of proxies attains at least the mean gain. |
| `cor:optimizer` | `optimizer_contains_bridge` | [Graft](../lean/AnomalyScore/Graft.lean) | Every maximizing tree metric contains the prescribed bridge. |
| `thm:robust` | `approximate_optimizer_deficit` | [Graft](../lean/AnomalyScore/Graft.lean) | Uniform perturbation and optimization error control the crossing deficit. |
| `lem:exchange` | `first_hit_completion` | [Algebra](../lean/AnomalyScore/Algebra.lean) | Equal conditional probabilities contribute one third of the survival mass. |
| `thm:population` | `exists_optimal` | [Signal](../lean/AnomalyScore/Signal.lean) | A maximum of the population objective exists. |
| `thm:population` | `square_optimal` | [Signal](../lean/AnomalyScore/Signal.lean) | Cut exchangeability and strict preference imply a network-wide resolution. |
| `lem:discount` | `discount_invariant` | [Penalty](../lean/AnomalyScore/Penalty.lean) | Discounting displayed topologies preserves cut exchangeability. |
| `lem:discount` | `discount_score` | [Penalty](../lean/AnomalyScore/Penalty.lean) | The discount charges each common displayed topology once. |
| `thm:penalty` | `penalty` | [Penalty](../lean/AnomalyScore/Penalty.lean) | Any tree within a tolerance below each true margin retains every true split. |
| `lem:support` | `support_error` | [Robust](../lean/AnomalyScore/Robust.lean) | At most one score contributes for each unordered quartet. |
| `thm:near` | `near_resolves` | [Robust](../lean/AnomalyScore/Robust.lean) | Every sufficiently accurate near optimum resolves the tree of blobs. |
| `lem:lip` | `centered_square_lipschitz` | [Algebra](../lean/AnomalyScore/Algebra.lean) | Concordance errors propagate through the scalar transform. |
| `prop:counts` | `unbiased_integer_identity` | [Algebra](../lean/AnomalyScore/Algebra.lean) | A common denominator reduces the unbiased criterion to integer scores. |
| `prop:counts` | `unbiased_plugin_difference` | [Algebra](../lean/AnomalyScore/Algebra.lean) | The plug-in bias has a closed form. |
| `prop:counts` | `ordered_pair_count_identity` | [Algebra](../lean/AnomalyScore/Algebra.lean) | The ordered-pair sum counts hits and misses. |
| `prop:counts` | `independent_pair_kernel` | [Algebra](../lean/AnomalyScore/Algebra.lean) | Independent observations give the desired kernel expectation. |
| `lem:bias` | `unbiased_error` | [Robust](../lean/AnomalyScore/Robust.lean) | The count correction is bounded uniformly over sample outcomes. |
| `lem:tails` | `one_sided_iid` | [Tail](../lean/AnomalyScore/Tail.lean) | One-sided Hoeffding bounds hold for the finite product law. |
| `lem:tails` | `crossing_tail` | [Sampling](../lean/AnomalyScore/Sampling.lean) | A single one-sided tail controls crossing one third. |
| `lem:stable` | `stable_start` | [Margin](../lean/AnomalyScore/Margin.lean) | Staying on the same sides of one third preserves a resolution. |
| `lem:stable` | `plugin_normalized` | [Sampling](../lean/AnomalyScore/Sampling.lean) | Binary gene trees give normalized empirical CFs. |
| `thm:risk` | `risk_estimate` | [Sampling](../lean/AnomalyScore/Sampling.lean) | The failure event is covered by the relevant alternative-coordinate tails. |
| `thm:risk` | `empirical_bound` | [Start](../lean/AnomalyScore/Start.lean) | The gap bound depends only on rooted displayed quartets. |
| `cor:start` | `start_consistency` | [Start](../lean/AnomalyScore/Start.lean) | A fixed pivot taxon gives a consistent starting resolution. |
| `lem:uniform` | `all_coordinates` | [Global](../lean/AnomalyScore/Global.lean) | The simultaneous error bound includes all quartet entries. |
| `thm:perturb` | `global_bound` | [Global](../lean/AnomalyScore/Global.lean) | A single probability bound covers all admissible perturbations and near optima. |
| `cor:opt` | `all_starts` | [Optimal](../lean/AnomalyScore/Optimal.lean) | Every empirical optimum for either criterion is a resolution with high probability. |
| `lem:line` | `tests_consistency` | [Pipeline](../lean/AnomalyScore/Pipeline.lean) | The line procedure is simultaneously correct on all valid inputs and all options. |
| `thm:combined` | `scan_pipeline` | [Pipeline](../lean/AnomalyScore/Pipeline.lean) | The local estimator and line procedure may use the same data. |
| `thm:combined` | `pipeline` | [Pipeline](../lean/AnomalyScore/Pipeline.lean) | Cut exchangeability extends the simultaneous event to optimized starting trees. |
| `thm:model` | `pointwise` | [Coalescent](../lean/AnomalyScore/Coalescent.lean) | The model law and the quartet table are linked at a fixed parameter. |
| `thm:model` | `generic_pipeline` | [Coalescent](../lean/AnomalyScore/Coalescent.lean) | For independent inheritance the necessary line conditions hold generically. |
| `thm:model` | `infer_network` | [Coalescent](../lean/AnomalyScore/Coalescent.lean) | The actual gene-tree law gives a consistent estimator without a supplied tree. |
