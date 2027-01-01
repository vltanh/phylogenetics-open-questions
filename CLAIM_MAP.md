# Proof guide

The [article](docs/paper.pdf) uses the same unit alignment distance for centers, medians and the graph construction. The [Challenge](lean/palomar/EditRadius/Challenge.lean) gives the definitions and comparison statements. The [Solution](lean/palomar/EditRadius/Solution.lean) uses proofs from `lean/EditRadius`. The [configuration](lean/palomar/EditRadius/comparator.json) lists the comparison targets under `EditRadiusChallenge`. The corresponding library namespace is `EditRadius`.

| Article | Library declarations and modules | Mathematical content |
| :--- | :--- | :--- |
| Main theorem | `center_iff` and `center_alphabet` in Main, `center_nodes` in CenterCost | Set the failure budget to zero, use one anchor and give every row budget $r$. The length predicate is unrestricted or selects a singleton. |
| Lemmas 1 and 2 | `lev_iff`, `length_tight` in Distance, `legal_sound`, `legal_complete` and `census_length` in Scripts | Minimum path cost, equality in the length bound and the script description. |
| Lemmas 3 to 5 | `edge_pair` and `cycle_spec` in Segments, `layer_spec` in Layer, `profile_count`, `key_count` and `query_count` in Sizes | Greedy segments, paths through layers, number of labels and branching data. |
| Proposition 6 | `transfer_distance` in Transfer | A legal realization keeping the observed keys of a shortest script cannot lose a successful comparison. |
| Lemma 7 and Equation (5) | `reach` and `visits_bound` in Explore, `finds_profile` in Feasible, `center_nodes` in CenterCost | Success through new keys and a bound on distinct states, specialized from Equation (6). |
| Lemmas 8 to 10 | `Track.quiet` in Quiet, `zero_displacement` and `period_cut` in Cuts, `erase_span` in Erase | Consistent cuts, aperiodic and periodic windows and the saving from an isolated group. |
| Lemmas 11 to 13 | `paint_all` in Colors, `carve_box` in Carve and `float_box` in Float | Preserving matches when changing letters, cutting out a period power and moving a block. |
| Theorem A and Lemma 14 | `supersequence_search` and `subsequence_search` in Caps | The search at the prescribed length is equivalent to feasibility for the respective one-direction edit problem. |
| Lemma 15, Theorem A and Corollary 16 | `Insertion.preserve_witness` in Scan, `Insertion.decision` in Certificate, `Insertion.returned_witness` and `Insertion.node_bound` in Traversal, `insertion_obstruction` in Direct | The direct search preserves a bounded extension down a branch. Its tree bounds the size of a failing sublist. |
| Theorem B and Proposition 17 | `center_alphabet`, `advice_count` in Advice, `center_nodes` | The tried anchors outnumber the exceptions. A branch uses suggestions from a sample of failed tests. |
| Lemma 18 and Proposition 19 | `disjoint_reps` in Represent and `single_sample` in Family | A disjointness representative and the reversed comparison preserve an intersection. |
| Theorem B | `preserve_counts` in Subfamily and `binary_obstruction` in Obstruction | A common sublist preserves the failure count capped at $t+1$ on all words. Every occurrence matters in the guarded binary example. |
| Lemmas 20 to 22 | `matching_distance` in Matching, `choice_count` in Discard, `choice_price` and `force_code` in Clique, `total_budget` in Grant | Increasing matchings, the edge gain and the bound on arbitrary words, including private symbols. |
| Theorem C | `clique_iff` in Simple, `hard_shape` in Corpus, `all_medians` in HardRadius, `clique_median`, `clique_constrained` and `clique_outliers` in Hardness | The graph selection predicate is equivalent to Clique on symmetric loopless graphs. The word lists have the prescribed diameter and optimum radii. |
| Equation (1) and Lemma 23 | `diameter_bound`, `group_support`, `heavy_bound` in Densities, `eligible_count` in EligibleCount and `median_segments` in Eligible | A bound from input diameter and the half-support argument locate the allowed segments. |
| Lemmas 24 and 25 | `template_bound` in Space, `greedy_sound` and `greedy_complete` in Placement, `cover_script` in Cover | Enumeration, earliest placement and existence of a description of a shortest median script. |
| Lemmas 26 and 27 | `draw_same` in Draw, `arrange` in Arrangement, `node_clean` in Away and `clean_bound` in Clean | Invariance of the comparison words and simultaneous cuts for a row avoiding the free starts. |
| Lemmas 28 and 29 | `adjacent_weights` in Floor, `extreme_weights` in Extreme, `combine_weights` and `power_weights` in Powers, `joint_weights` in Independent and `node_law` in NodeWeights | Integer weights with an equality certificate, product construction and mass bound. |
| Lemmas 30 and 31 | `same_cost` in Ties, `median_pivot` and `no_signal` in Signal | Rows attaining equality cannot distinguish placements. A nonempty list of strict rows mentions a correct start frequently along a solution branch. |
| Theorem D and Equation (13) | `find_median` in Median, `candidates_inside` in Alphabet and `median_nodes` in MedCost | The search space contains a global minimizer and satisfies the stated finite bound. |

The [formal audit](docs/REPORT.md) describes the choices, input representation and work counted by the formal statements. The paper converts these bounds to running times.
