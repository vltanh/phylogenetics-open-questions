# Proof map

The [manuscript](paper.tex) numbers the statements in proof order. Each row links to the library module proving the result. The [Challenge](../lean/palomar/ThinBinets/Challenge.lean) and [Solution](../lean/palomar/ThinBinets/Solution.lean) export the name in the namespace `ThinBinetsChallenge`. The [target map](theorem-map.tsv) gives the fully qualified names.

The formal model uses [words and expressions](../lean/ThinBinets/Defs.lean), [plans, orders and boards](../lean/ThinBinets/Types.lean), [directional scores](../lean/ThinBinets/SparseData.lean), [rank words](../lean/ThinBinets/ChainData.lean), [affine search](../lean/ThinBinets/SampleData.lean), [ordered ternary probes](../lean/ThinBinets/GapData.lean) and [copy weights](../lean/ThinBinets/LiftData.lean).

| Paper label | Proof module | Name | Statement |
| --- | --- | --- | --- |
| `lem:pull` | [Presentation](../lean/ThinBinets/Presentation.lean) | `plan_pull` | Substitution preserves the label of every pair. |
| `lem:forward` | [Presentation](../lean/ThinBinets/Presentation.lean) | `expr_plan` | Every expression has a split plan with the same pair labels. |
| `lem:realize` | [Presentation](../lean/ThinBinets/Presentation.lean) | `plan_expr` | Pruning empty sides and expanding terminal blocks gives a genuine expression. |
| `lem:twin` | [Ranks](../lean/ThinBinets/Ranks.lean) | `orders` | Two linear orders determine every pair label of a split plan. |
| `lem:ties` | [Blocks](../lean/ThinBinets/Blocks.lean) | `one_collision` | Each point collides with at most the integer part of the average block size. |
| `lem:mass` | [Blocks](../lean/ThinBinets/Blocks.lean) | `total_collision` | The total ordered collision mass is at most the squared population divided by the block count. |
| `thm:grid` | [Blocks](../lean/ThinBinets/Blocks.lean) | `grid_approx` | A bounded template and a board assignment lose at most two collision masses. |
| `thm:moment` | [Counting](../lean/ThinBinets/Counting.lean) | `moment_identity` | The exponential moment factors over all coordinates. |
| `lem:bad` | [Counting](../lean/ThinBinets/Counting.lean) | `bad_count_bound` | The exponential moment bounds the size of the union of agreement tails. |
| `thm:finite` | [Counting](../lean/ThinBinets/Counting.lean) | `finite_obstruction` | An exact numerical inequality certifies a word outside every agreement tail. |
| `lem:read` | [Counting](../lean/ThinBinets/Counting.lean) | `read_encode` | Reading an encoded prefix pushes the expression onto the remaining stack. |
| `lem:length` | [Counting](../lean/ThinBinets/Counting.lean) | `encode_length` | The token count plus one equals twice the leaf count. |
| `lem:cover` | [Counting](../lean/ThinBinets/Counting.lean) | `expression_is_encoded` | The fixed-length code family covers every expression with the prescribed number of leaves. |
| `lem:codes` | [Counting](../lean/ThinBinets/Counting.lean) | `code_card` | The cardinality of the fixed-length code family is an explicit power. |
| `thm:binet` | [Counting](../lean/ThinBinets/Counting.lean) | `binet_obstruction` | The certificate applies to the profiles of arbitrary triangle expressions. |
| `lem:margin` | [Asymptotic](../lean/ThinBinets/Asymptotic.lean) | `momentGap_pos` | Every positive slack gives a positive logarithmic margin. |
| `lem:entropy` | [Asymptotic](../lean/ThinBinets/Asymptotic.lean) | `prefix_entropy_eventually_lt` | The logarithm of the code count is subquadratic. |
| `lem:pairs` | [Asymptotic](../lean/ThinBinets/Asymptotic.lean) | `pair_card_cast` | The pair count equals half the product of the taxon count and its predecessor. |
| `lem:power` | [Asymptotic](../lean/ThinBinets/Asymptotic.lean) | `power_certificate_of_entropy` | Exponentiation turns the entropy bound into a finite certificate. |
| `lem:eventual` | [Asymptotic](../lean/ThinBinets/Asymptotic.lean) | `binet_certificate_eventually` | The power certificate holds eventually for each positive slack. |
| `thm:sharp` | [Asymptotic](../lean/ThinBinets/Asymptotic.lean) | `asymptotic_third_obstruction` | Dense thin words force asymptotically at most one third agreement. |
| `lem:signs` | [Signs](../lean/ThinBinets/Signs.lean) | `sign_moments` | The sign sum has second moment equal to the squared norm and fourth moment at most three times its square. |
| `lem:l1` | [Signs](../lean/ThinBinets/Signs.lean) | `absolute_signs` | The expected absolute sum controls the squared norm divided by twice a root bound. |
| `lem:cut` | [Signs](../lean/ThinBinets/Signs.lean) | `large_cut` | A cut exposes aggregate absolute imbalance proportional to the single directions. |
| `lem:expose` | [Exposure](../lean/ThinBinets/Exposure.lean) | `expose_bits` | Conditional choices reach at least the average value of any Boolean objective. |
| `lem:sweep` | [Sweep](../lean/ThinBinets/Sweep.lean) | `sweep_gain` | Cyclic rotations of the sign classes and opposite within-class orders capture a quarter of the exposed imbalance. |
| `thm:ordered` | [Sweep](../lean/ThinBinets/Sweep.lean) | `order_gain` | A deterministic cut and rotation give a linear order with surplus proportional to the single directions. |
| `lem:linear` | [Approx](../lean/ThinBinets/Approx.lean) | `realize_order` | A series expression realizes a prescribed total order. |
| `lem:upper` | [Approx](../lean/ThinBinets/Approx.lean) | `upper_opt` | A split plan can collect at most one direction per pair even with both directions requested. |
| `thm:sparse` | [Approx](../lean/ThinBinets/Approx.lean) | `sparse_ratio` | Comparing the order with the all-tree plan improves the approximation ratio for every finite taxon count. |
| `thm:input` | [Approx](../lean/ThinBinets/Approx.lean) | `input_bound` | The same construction covers a third of the input and gains a finite surplus without opposite directions. |
| `thm:lower` | [Words](../lean/ThinBinets/Words.lean) | `word_lower` | Every complete thin word admits a split plan with a reciprocal square root surplus. |
| `lem:jump` | [Moment](../lean/ThinBinets/Moment.lean) | `jump_moment` | An exponential bound on the agreement difference depends only on the number of differing predictions. |
| `lem:select` | [Moment](../lean/ThinBinets/Moment.lean) | `selected_jump` | A code for a data-dependent pair of predictions bounds its mean advantage. |
| `lem:adjacent` | [Coarse](../lean/ThinBinets/Coarse.lean) | `adjacent` | Successive rank grids disagree on at most four times the coarse collision budget. |
| `lem:increment` | [Chain](../lean/ThinBinets/Chain.lean) | `mean_increment` | Even a plan chosen after seeing the word has small average gain from a finer grid. |
| `thm:rate` | [Chain](../lean/ThinBinets/Chain.lean) | `third_rate` | On some complete thin input every split plan has excess agreement at most twenty times the taxon count to the power three halves. |
| `thm:window` | [Words](../lean/ThinBinets/Words.lean) | `finite_window` | The least attainable optimum fraction on complete thin inputs differs from one third by order inverse square root. |
| `lem:orth` | [Variance](../lean/ThinBinets/Variance.lean) | `orthogonal` | Centred functions at different arguments of a random affine map are orthogonal. |
| `lem:variance` | [Variance](../lean/ThinBinets/Variance.lean) | `variance_bound` | A sum along an affine sample has mean square at most the sum of the individual bounds. |
| `lem:mae` | [Variance](../lean/ThinBinets/Variance.lean) | `absolute_bound` | The mean absolute error of affine sampling is small for a sufficiently large sample. |
| `lem:sample` | [Variance](../lean/ThinBinets/Variance.lean) | `joint_sample` | One affine sample simultaneously controls the aggregate error of a family of functions. |
| `lem:greedy` | [Greedy](../lean/ThinBinets/Greedy.lean) | `greedy_exists` | Choosing a best response at each step produces a full assignment. |
| `lem:telescoping` | [Greedy](../lean/ThinBinets/Greedy.lean) | `telescope` | The loss is the sum of the local changes against the reference suffix. |
| `thm:menu` | [Greedy](../lean/ThinBinets/Greedy.lean) | `template_bound` | The best sampled candidate competes with every assignment to each fixed template. |
| `thm:dense` | [Greedy](../lean/ThinBinets/Greedy.lean) | `dense_bound` | Board coarsening and the affine sample give an additive approximation to the full optimum. |
| `lem:trials` | [Search](../lean/ThinBinets/Search.lean) | `trial_count` | The number of trials is bounded by the table, line and sample-label choices. |
| `thm:search` | [Search](../lean/ThinBinets/Search.lean) | `search_exists` | Enumerating the trials and taking a maximum gives a winner. |
| `thm:relative` | [Relative](../lean/ThinBinets/Relative.lean) | `dense_ratio` | A sufficiently fine board and long sample give relative error at most epsilon on dense inputs. |
| `lem:cousins` | [Cousins](../lean/ThinBinets/Cousins.lean) | `cousin_test` | Replacing each ternary branch by a parallel pair followed by a series split satisfies every ordered cousin test. |
| `lem:complete` | [Cousins](../lean/ThinBinets/Cousins.lean) | `completeness` | High payoff in the ternary tree problem yields a high weighted binet score. |
| `lem:iid` | [Cousins](../lean/ThinBinets/Cousins.lean) | `iid_third` | Independent labels score one third for the board query under every common distribution. |
| `lem:local` | [LocalGap](../lean/ThinBinets/LocalGap.lean) | `probe_bound` | On any mixing probe the weighted score is bounded by one third, the mixing error and the two tie masses. |
| `thm:sound` | [LocalGap](../lean/ThinBinets/LocalGap.lean) | `soundness` | Low ternary payoff for every ordering forces low weighted binet agreement. |
| `lem:randompair` | [Envelope](../lean/ThinBinets/Envelope.lean) | `random_pair` | A fixed distinct pair collides in a uniformly permuted order with probability at most twice the reciprocal block count. |
| `thm:envelope` | [Envelope](../lean/ThinBinets/Envelope.lean) | `random_order` | Under a random relative order the expected payoff is at most twice the reciprocal block count, for any dependence of tree shape on order. |
| `lem:compile` | [Compiling](../lean/ThinBinets/Compiling.lean) | `compile_tests` | Aggregating the weighted probes gives one triangular reward table with the same value on every split plan. |
| `lem:palette` | [Round](../lean/ThinBinets/Round.lean) | `palette` | Disjoint residue sets approximate each pair's weights to within one residue and preserve zero weights. |
| `lem:thin` | [Round](../lean/ThinBinets/Round.lean) | `sparse_blow` | Rounding an oriented reward table gives a thin instance on the clone set. |
| `lem:rectangle` | [Rectangles](../lean/ThinBinets/Rectangles.lean) | `rectangle` | Rounded labels approximate their target weights on every rectangle. |
| `thm:distort` | [Blowup](../lean/ThinBinets/Blowup.lean) | `distortion` | For every clone plan the difference between the integral and fractional scores has a uniform bound. |
| `lem:up` | [Lift](../lean/ThinBinets/Lift.lean) | `lift_plan` | A plan pulled back over clone classes scales the fractional score by the squared class size. |
| `lem:down` | [Lift](../lean/ThinBinets/Lift.lean) | `project_plan` | One representative from each class attains at least the normalized fractional clone score. |
| `thm:gap` | [Gap](../lean/ThinBinets/Gap.lean) | `thin_gap` | Every rounded palette converts the weighted promise gap to a thin unweighted one. |

## Scope

Lean verifies the claims on finite sets, their numerical consequences and the eventual estimates. The proof of the approximation ratio uses finite scores, and the search theorem specifies how guesses, greedy choices and the selected maximum relate. Runtime and representation costs use the paper's analysis. The source network theorems and the mixing and hardness results for ordered trees are cited background. The [scope report](REPORT.md) identifies the hypotheses of the gap reduction.
