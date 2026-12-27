# Proof map for quarnet consensus

The [paper](paper.pdf) considers simple binary triangle-free semi-directed level-1 networks on at least four named leaves. The formal model uses finite combinatorial encodings. Theorems 1 through 5 apply to a specified gall. Lemma 6 and Theorems 7 and 8 concern every permitted rooted plan. Lemma 9 and Theorem 10 treat the projection bound for varying topology.

## Interpretation

* [WordDefs](../lean/GallConsensus/WordDefs.lean) encodes ordinary port words and weighted quartet observations. Theorem 1 describes their restrictions and counts. Theorem 2 proves optimality on orders of the given ordinary ports. The paper derives the word model from pruning a graph.
* [Defs](../lean/GallConsensus/Defs.lean) and [TaxonDefs](../lean/GallConsensus/TaxonDefs.lean) give rankings, replicated anchor taxa, actual four-subsets and raw scores for the reduction. The paper justifies the zero loss assigned to quartets that revisit a port in the common scaffold.
* In [ForestDefs](../lean/GallConsensus/ForestDefs.lean) a cluster starts by choosing the distinguished child. The chain orders the other children, with an empty move denoting insertion of the parent port. When there are just two children the graph vertex is a tree fork. The paper proves that rooting at an admissible leaf and expanding these pieces covers the entire candidate class. It derives the rules for `owner` and `call` by graph restriction.
* Lean proves that each four-subset has exactly one well-formed view and that `consensusValue` is attained. In particular `joint_consensus` returns a permitted winning plan, its view table and a proof of minimum penalty among all permitted tables. This part accepts any nonempty finite collection of natural-number labels and any natural-number penalty function. The plurality implication requires a permitted plan realizing the strict winner on each quartet, with winning frequencies at most the corresponding totals. The paper proves that equality of all these views identifies the semi-directed network up to label-preserving isomorphism.
* [SliceDefs](../lean/GallConsensus/SliceDefs.lean) encodes the local projection data. Theorem 10 uses a set of scores containing every raw fixed-gall score, where each member bounds from above a sum of slice scores. The [path argument](independent-review.md) supplies those hypotheses for networks. The graph interpretations, running times, complexity classification and the cited Kemeny result are mathematical arguments in the paper.

[Theorem 11](paper.tex) defines the conditional cost by requiring one quartet view. The formal threshold applies to any attainable view and uses a bound on one matching plan. The manuscript proves that every valid view extends to a network. The lower bound covers all score increases between zero and the vote budget. The sharp construction adds repeated votes at the specified quartet. `Outside` represents a path to a state, paying for the sibling at each move. `outside_iff` proves the equivalence for every score budget. The manuscript derives the order of evaluation and the complexity of keeping only the least cost at each state.

## Declarations

The table gives proof names in `GallConsensus`. Corresponding [Challenge](../lean/palomar/GallConsensus/Challenge.lean) and [Solution](../lean/palomar/GallConsensus/Solution.lean) declarations use `GallConsensusChallenge`. The [Comparator configuration](../lean/palomar/GallConsensus/comparator.json) specifies the target order.

| Paper | Proof file | Name | Scope |
| --- | --- | --- | --- |
| Theorem 1 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `port_deletion_commutes` | Port deletion |
| Theorem 1 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `cycle_word_pruning` | Hybrid-port normal form |
| Theorem 1 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `path_word_pruning` | Absent-hybrid normal form |
| Theorem 1 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `quartet_types` | Taxon-quartet classification |
| Theorem 1 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `four_port_multiplicity` | All attachment sizes |
| Theorem 2 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `cycle_charged_once` | Three-port charge |
| Theorem 2 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `tree_charged_once` | Four-port charge |
| Theorem 2 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `gall_route_eq` | Actual quarnet objective |
| Theorem 2 | [Quarnets](../lean/GallConsensus/Quarnets.lean) | `exact_gall_consensus` | Exact optimality |
| Theorem 2 | [Bellman](../lean/GallConsensus/Bellman.lean) | `state_count` | Subset count |
| Lemma 3 | [Anchor](../lean/GallConsensus/Anchor.lean) | `repairRank_lt` | Repair rank range |
| Lemma 3 | [Anchor](../lean/GallConsensus/Anchor.lean) | `repairRank_injective` | Repair injection |
| Lemma 3 | [Anchor](../lean/GallConsensus/Anchor.lean) | `repair_pair_loss` | Pairwise inequality |
| Lemma 4 | [Decomposition](../lean/GallConsensus/Decomposition.lean) | `rawDistance_eq_fullDistance` | Actual taxon-count decomposition |
| Lemma 4 | [Amplification](../lean/GallConsensus/Amplification.lean) | `fullScore_expansion` | Full profile decomposition |
| Lemma 4 | [Amplification](../lean/GallConsensus/Amplification.lean) | `remainder_le` | Residual cap |
| Lemma 4 | [Amplification](../lean/GallConsensus/Amplification.lean) | `residualCap_lt_square` | Exact polynomial scale |
| Lemma 4 | [Amplification](../lean/GallConsensus/Amplification.lean) | `fullScore_threshold_iff` | Integer threshold |
| Theorem 5 | [Decomposition](../lean/GallConsensus/Decomposition.lean) | `taxon_quartet_reduction` | Explicit Kemeny equivalence |
| Lemma 6 | [Charge](../lean/GallConsensus/Charge.lean) | `hybrid_owner` | Two selected hybrid descendants trigger the split at an eligible cluster |
| Lemma 6 | [Charge](../lean/GallConsensus/Charge.lean) | `crossing_owner` | A chain charges a quartet when a small block reaches the second ordinary selection |
| Lemma 6 | [Charge](../lean/GallConsensus/Charge.lean) | `ownership` | The number of views equals the eligibility indicator on each coherent state |
| Lemma 6 | [Charge](../lean/GallConsensus/Charge.lean) | `unique_view` | A completed plan assigns one view to each quartet |
| Lemma 6 | [Sound](../lean/GallConsensus/Sound.lean) | `local_shape` | Each local charge specifies either a split or a marked cycle on the quartet |
| Lemma 6 | [Sound](../lean/GallConsensus/Sound.lean) | `decoded_quartet` | Every complete plan produces a well-formed view of each quartet |
| Theorem 7 | [Optimal](../lean/GallConsensus/Optimal.lean) | `move_decreases` | Both successor capacities strictly decrease |
| Theorem 7 | [Optimal](../lean/GallConsensus/Optimal.lean) | `score_take` | The plan score is the local charge plus the successor scores |
| Theorem 7 | [Optimal](../lean/GallConsensus/Optimal.lean) | `attain_piece` | With sufficient fuel the recurrence attains the least score on a piece |
| Theorem 7 | [Optimal](../lean/GallConsensus/Optimal.lean) | `exact_consensus` | Optimization over all root choices and plans attains the least total penalty |
| Theorem 7 | [Joint](../lean/GallConsensus/Joint.lean) | `joint_consensus` | The winning view table has one valid entry per quartet and minimizes the sum of penalties among attainable tables |
| Theorem 8 | [Sound](../lean/GallConsensus/Sound.lean) | `plurality_recovery` | A compatible strict plurality forces every optimal plan to recover each winning view |
| Lemma 9 | [Slices](../lean/GallConsensus/Slices.lean) | `slice_ranking` | Every projected slice admits a ranking with no more disagreements against any profile |
| Theorem 10 | [Slices](../lean/GallConsensus/Slices.lean) | `slice_threshold` | A slice sum within threshold gives a ranking within budget |
| Theorem 10 | [Slices](../lean/GallConsensus/Slices.lean) | `general_threshold` | Admitting the fixed-gall scores and bounding each score by the slice sum gives exact threshold equivalence |
| Theorem 11 | [Support](../lean/GallConsensus/Support.lean) | `support_cost` | Supporting a view adds the specified cost precisely to plans that disagree. |
| Theorem 11 | [Support](../lean/GallConsensus/Support.lean) | `conditional_optimum` | The modified optimum equals the best attainable cost for a specified view. |
| Theorem 11 | [Support](../lean/GallConsensus/Support.lean) | `vote_threshold` | The conditional gap is the least support needed to place a view in an optimum. |
| Theorem 11 | [Outside](../lean/GallConsensus/Outside.lean) | `outside_iff` | A root path through a charge fits the budget exactly when some full plan with that view fits the budget. |

The [audit](../lean/scripts/Audit.lean) collects axioms for library and Solution declarations. Its dependency report links proof declarations to the labels in the [paper routes](paper_routes.tsv). The [dependency notes](route_differences.tsv) explain where the graph arguments enter the article. The [verification guide](../VERIFICATION.md) gives reproduction commands.
