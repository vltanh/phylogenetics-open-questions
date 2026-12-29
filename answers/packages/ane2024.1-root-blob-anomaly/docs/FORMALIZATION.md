# Statement and proof map

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Comparator statements](../lean/palomar/RootBlob/Challenge.lean) · [Verification](../VERIFICATION.md)

## Biological meaning of the hypotheses

The [population network](../lean/RootBlob/ProcessDefs.lean) is a finite directed acyclic population system in a specified order. The root has a terminal self-loop. At a locus each row is a probability distribution on older populations. A common hybrid choice row can be implemented by a position of length zero. The score `Network.raw` is the first-coalescence recursion on this system. It uses the actual rate of the available unordered pairs on each interval and their relative rates at the root. Zero available pairs give unit survival. The independence assumption is conditional on the locus variable.

The [entrance proof](../lean/RootBlob/ProcessNetwork.lean) needs neither a bound on the number of hybrids nor a genealogy consistency hypothesis. It proves integrability and the quantitative inequalities over an arbitrary probability space with measurable parental probabilities. The [switching test](../lean/RootBlob/ProcessSignal.lean) requires every deterministic switching to belong to the support. Under the correlated model this follows from positive Dirichlet density or, at common inheritance, positive switching masses. These distribution-specific support and moment observations and the assignment of a species network's edges to positions are manuscript arguments.

For [Ané et al., Conjecture 6](https://doi.org/10.1007/s00285-024-02050-7), the two exterior pairs first travel on separate stems. The [stem calculation](../lean/RootBlob/ProcessEdge.lean) gives the bound and equality conditions before and after that travel. The unique nonnegative length is for the matching response at the entrances. Interpreting it as a replacement edge uses the source paper's Theorem 4.

## Cycle criterion

[Peel](../lean/RootBlob/Peel.lean) proves minimality of a missing quartet and characterizes strictness in a cycle-free reduction. The implication from hard anomaly to cycle has an explicit [TreeHybridRules](../lean/RootBlob/PeelDefs.lean) premise. A tree terminal has a path of nonnegative ordinary intervals or computed trapped-root lengths. A split has two lower-rank children, a convex combination of CFs, union of displayed sets and upward propagation of cycle witnesses. The cycle predicate concerns display of a subnetwork with a triangle and two taxa below its hybrid.

The application to Conjecture 7 uses the tree replacement, lowest-hybrid lemma and graph reduction in Ané et al., Theorem 4, Lemma 11 and the proof of Theorem 8. The Lean theorem covers the reduction induction. It does not derive the graph alternatives from a raw semidirected graph or construct an embedding of the triangle.

## Other models in the paper

The [funnel comparison](../lean/RootBlob/ProcessFunnel.lean) requires each interval to be unavailable to one side, as determined by single-lineage flow. The [star calculation](../lean/RootBlob/ProcessStar.lean) starts from independent attachment draws for each fixed vector of weights. Its special single-active-edge calculation states the moment and integrability conditions explicitly.

The [genealogy-family theorem](../lean/RootBlob/GenealogyModel.lean) assumes consistent mixed-pair marginals over all sample sizes. The [clock proof](../lean/RootBlob/ClockCapacity.lean) removes dependence on the admissible upper bound on lineage count. Ordered pair ticks run at half the rate per ordered pair to give unit rate to each unordered pair. The pruning and parental routing theorems concern finite active forests. The direct network proof does not require constructing a projective family of full labelled genealogies.

## Declarations

Each name in the middle column is in `RootBlobChallenge`. The [machine-readable table](theorem-map.tsv) gives its qualified library declaration. [Dependencies](paper_routes.tsv) refer to the proof of each numbered result.

| TeX label | Comparator target | Lean module | Meaning |
| --- | --- | --- | --- |
| `lem:move` | `route_preserves_good` | [ProcessMove](../lean/RootBlob/ProcessMove.lean) | A stochastic transition preserves the entry and slice bounds. |
| `lem:wait` | `resolve_estimates` | [ProcessWait](../lean/RootBlob/ProcessWait.lean) | Forced resolution gives a contrast bound and a zero-contrast comparison. |
| `lem:wait` | `wait_preserves_good` | [ProcessWait](../lean/RootBlob/ProcessWait.lean) | An interval multiplies the common lower parameter by its pair survival. |
| `lem:plan` | `good` | [ProcessPlan](../lean/RootBlob/ProcessPlan.lean) | Every finite plan preserves quartet laws and the entry and slice bounds. |
| `lem:energy` | `quartet_energy_identity` | [QuartetAverage](../lean/RootBlob/QuartetAverage.lean) | Subtracting one third gives a signed quadratic energy. |
| `thm:separation` | `separation` | [ProcessPlan](../lean/RootBlob/ProcessPlan.lean) | The sum of weighted occupancy contrasts gives a quantitative lower bound. |
| `thm:separation` | `equality_criterion` | [ProcessPlan](../lean/RootBlob/ProcessPlan.lean) | Equality holds exactly when every positive interval is balanced. |
| `lem:raw` | `first_eq_wait` | [ProcessRaw](../lean/RootBlob/ProcessRaw.lean) | The first-merger recursion reduces to the pair-survival operator. |
| `lem:raw` | `raw_eq` | [ProcessRaw](../lean/RootBlob/ProcessRaw.lean) | All surviving lineages reach the root and the network recursions agree. |
| `thm:entrance` | `integrable_contrast` | [ProcessNetwork](../lean/RootBlob/ProcessNetwork.lean) | The occupancy contrast is integrable under the locus law. |
| `thm:entrance` | `matching_bounds` | [ProcessNetwork](../lean/RootBlob/ProcessNetwork.lean) | Locus integration gives lower and upper bounds at the entrances. |
| `thm:entrance` | `matching_interval` | [ProcessNetwork](../lean/RootBlob/ProcessNetwork.lean) | The matching probability lies in the half-open interval from one third to one. |
| `thm:entrance` | `matching_criterion` | [ProcessNetwork](../lean/RootBlob/ProcessNetwork.lean) | Uniformity is equivalent to balance at almost every locus. |
| `thm:entrance` | `discordant` | [ProcessEdge](../lean/RootBlob/ProcessEdge.lean) | Both discordant probabilities equal half the residual mass. |
| `thm:switch` | `switching_criterion` | [ProcessSignal](../lean/RootBlob/ProcessSignal.lean) | With all switchings in the support, equality is a deterministic path test. |
| `thm:root` | `stemmed_bounds` | [ProcessEdge](../lean/RootBlob/ProcessEdge.lean) | Stem lengths strengthen the lower bound and determine the equality condition. |
| `thm:root` | `effective_bounds` | [ProcessEdge](../lean/RootBlob/ProcessEdge.lean) | The equivalent tree edge is unique, nonnegative and bounded by total length. |
| `thm:root` | `effective_stemmed` | [ProcessEdge](../lean/RootBlob/ProcessEdge.lean) | The effective length is additive over separate stems. |
| `lem:peel` | `decomposition` | [Peel](../lean/RootBlob/Peel.lean) | A cycle-free reduction separates the uniform and resolved masses. |
| `lem:peel` | `positive_iff` | [Peel](../lean/RootBlob/Peel.lean) | Positive resolved mass is equivalent to a positive-length occurrence. |
| `lem:peel` | `missing_minimal` | [Peel](../lean/RootBlob/Peel.lean) | A missing topology is minimal, with strict comparison exactly at positive occurrences. |
| `thm:cycle` | `anomaly_requires_cycle` | [Peel](../lean/RootBlob/Peel.lean) | Under the tree and hybrid reduction rules a hard anomaly forces a cycle. |
| `lem:funnel` | `funnel` | [ProcessFunnel](../lean/RootBlob/ProcessFunnel.lean) | Exclusive funnel coalescences can only favor the matching quartet. |
| `lem:allocation` | `allocationCF_eq_starCF` | [Star](../lean/RootBlob/Star.lean) | The wedge allocation sum equals the star formula. |
| `lem:allocation` | `star_allocation` | [ProcessStar](../lean/RootBlob/ProcessStar.lean) | The star population recursion gives the allocation sum. |
| `lem:allocation` | `funnel_star` | [ProcessStar](../lean/RootBlob/ProcessStar.lean) | The formula bounds the score after exclusive funnels. |
| `thm:certificate` | `certificate_identity` | [Star](../lean/RootBlob/Star.lean) | The excess splits into a weighted energy and a square. |
| `thm:certificate` | `allocationCF_nonanomalous` | [Star](../lean/RootBlob/Star.lean) | The allocation probability is at least one third. |
| `thm:certificate` | `starCF_lower_bound` | [Star](../lean/RootBlob/Star.lean) | Dropping the square gives a moment lower bound. |
| `thm:certificate` | `starCF_strict` | [Star](../lean/RootBlob/Star.lean) | Positive energy and self-moment below one imply strictness. |
| `thm:certificate` | `identical_exits` | [Star](../lean/RootBlob/Star.lean) | Identical exit laws give equality. |
| `cor:mix` | `mixture_nonanomalous` | [Star](../lean/RootBlob/Star.lean) | Finite averaging preserves the one-third bound. |
| `cor:mix` | `coupling_monotone` | [Star](../lean/RootBlob/Star.lean) | Finite averaging preserves a pointwise comparison. |
| `cor:single` | `single_edge_average` | [ProcessStar](../lean/RootBlob/ProcessStar.lean) | A shared star edge and symmetric exit moments give an exact linear response in the inheritance correlation. |
| `lem:laws` | `quartet_laws` | [TreeLaws](../lean/RootBlob/TreeLaws.lean) | The finite binary genealogy kernel satisfies quartet laws. |
| `thm:psd` | `quartet_psd` | [TreePSD](../lean/RootBlob/TreePSD.lean) | The quartet kernel of a binary tree has positive semidefinite slices. |
| `thm:psd` | `quartet_slice_positive` | [Certificates](../lean/RootBlob/Certificates.lean) | Every signed quartet slice of a binary genealogy is nonnegative. |
| `thm:paired` | `quartet_energy` | [Certificates](../lean/RootBlob/Certificates.lean) | The energy formula applies to repeated finite leaf samples. |
| `thm:paired` | `paired_sampling_bound` | [QuartetAverage](../lean/RootBlob/QuartetAverage.lean) | Quartet laws and nonnegative slices suffice for paired sampling. |
| `thm:paired` | `paired_sampling` | [Certificates](../lean/RootBlob/Certificates.lean) | Independent sampling from paired leaf distributions gives the bound. |
| `thm:extension` | `finite_sampling_identity` | [Sampling](../lean/RootBlob/Sampling.lean) | The exact finite correction counts collisions within each pair. |
| `thm:extension` | `projective_finite_bound` | [Sampling](../lean/RootBlob/Sampling.lean) | The correction obeys the paired bound under consistent marginals and the clone convention. |
| `thm:extension` | `two_population_matching_bound` | [GenealogyModel](../lean/RootBlob/GenealogyModel.lean) | A consistent family of finite genealogies gives the limiting bound. |
| `cor:genealogy` | `genealogy_stem_bound` | [GenealogyModel](../lean/RootBlob/GenealogyModel.lean) | Multiplying by stem survival gives a quantitative bound. |
| `cor:genealogy` | `genealogy_stem_strict` | [GenealogyModel](../lean/RootBlob/GenealogyModel.lean) | A positive chance of early coalescence gives strictness. |
| `cor:genealogy` | `matching_dominates_equal_alternatives` | [GenealogyModel](../lean/RootBlob/GenealogyModel.lean) | At least one third dominates equal alternatives. |
| `thm:generator` | `pair_clock_restriction` | [Certificates](../lean/RootBlob/Certificates.lean) | Pruning commutes with the real generator on order-invariant tests. |
| `thm:routing` | `conditional_parental_routing` | [Certificates](../lean/RootBlob/Certificates.lean) | Conditional parental routing commutes with pruning. |
| `thm:routing` | `finite_latent_parental_routing` | [Certificates](../lean/RootBlob/Certificates.lean) | A finite latent mixture preserves the routing identity. |
| `thm:clocks` | `finite_clock_histories` | [Certificates](../lean/RootBlob/Certificates.lean) | The padded histories have the predicted size and exact retained counts. |
| `thm:clocks` | `clockProbability_pruning` | [ClockMixture](../lean/RootBlob/ClockMixture.lean) | The normalized event identities hold at each history length. |
| `thm:clocks` | `clockProbability_le_one` | [ClockMixture](../lean/RootBlob/ClockMixture.lean) | A positive capacity bounds each normalized frequency by one. |
| `thm:clocks` | `finite_clock_probability_pruning` | [Certificates](../lean/RootBlob/Certificates.lean) | Normalization preserves the finite restriction identity. |
| `thm:poisson` | `poissonClockWeight_hasSum` | [ClockMixture](../lean/RootBlob/ClockMixture.lean) | The capacity-scaled Poisson series sums to one. |
| `thm:poisson` | `poisson_clock_weights` | [Certificates](../lean/RootBlob/Certificates.lean) | The Poisson weights are nonnegative and normalized. |
| `thm:poisson` | `poissonClockProbability_summable` | [ClockMixture](../lean/RootBlob/ClockMixture.lean) | A probability mass majorant gives convergence of the event series. |
| `thm:poisson` | `poisson_clock_probability` | [Certificates](../lean/RootBlob/Certificates.lean) | The mixed event series converges and gives a probability. |
| `thm:poisson` | `poissonClockProbability_pruning` | [ClockMixture](../lean/RootBlob/ClockMixture.lean) | The pruning identity holds termwise in the common-capacity series. |
| `thm:poisson` | `poisson_clock_pruning` | [Certificates](../lean/RootBlob/Certificates.lean) | Pruning commutes with Poisson mixing at common capacity. |
| `thm:capacity` | `capacity_independent` | [ClockCapacity](../lean/RootBlob/ClockCapacity.lean) | The continuous-time event probability is independent of admissible capacity. |
| `thm:capacity` | `poisson_pruning_any_capacity` | [ClockCapacity](../lean/RootBlob/ClockCapacity.lean) | Pruning permits different capacities before and after restriction. |
