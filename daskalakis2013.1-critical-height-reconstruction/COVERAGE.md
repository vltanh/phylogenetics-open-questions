# Paper–Lean correspondence

All listed Lean proofs are **uncompiled drafts**. Static matching is not kernel verification.

| Paper statement or step | Lean declarations | Exact scope |
|---|---|---|
| Critical length generator | `generator_first`, `generator_second` | Literal generator applied to the first two coordinate polynomials. |
| Prefix variance estimates | `prefix_variance_bound`, `root_prefix_variance_bound` | Bounds the displayed critical second-moment formula for arbitrary allowed real parameters. |
| Equation (3), availability | `root_tail` | Actual finite law; derives the tail from centered second-moment and mean bounds and the vertex count. |
| Lemma 3, endpoint control | `endpoint_tail` | Actual finite law, deterministic mean-shift bound and second moments; includes the count of inspected endpoints. |
| Lemma 4, homology sandwich | `homology_sandwich`, `homology_card_sandwich`, `survival_deviation` | Actual finite surviving-site sets and order-preserving rank/prefix maps; both inclusions and the count deviation. |
| Lemma 4, survival tail | `survival_tail` | Finite law of the interval counts; derives the union tail from centered second moments. |
| Lemma 5, separated blocks | `enlarged_intervals_disjoint` | Disjointness of the enlarged ancestral coordinate intervals. |
| Lemma 5, fourth moments | `fourth_moment_recurrence`, `fourth_moment_bound`, `block_product_variance` | The iid fourth-moment recurrence and its bound; the product bound is derived from actual finite fourth moments. The iid-law realization of the recurrence is background, not encoded as a full product-law construction. |
| Lemma 5, averaging | `centered_sum_moment`, `average_moment_bound` | Exact finite weighted sums; derives the average second moment from zero centered cross moments. |
| Conditional bias | `average_bias` | Derives the estimator bias from all actual per-block homology counts. |
| Theorem 6, four-term risk | `finite_reconstruction_certificate` | Actual finite law over descriptors and conditional finite state laws; derives all three bad-event tails and the conditional output tail. Explicit conditional mean/second-moment hypotheses are discharged on paper by the homology calculation. |
| Theorem 1, sampling parameters | `four_term_budget`, `floor_radius`, `bias_budget`, `design_budget` | Complete scalar budget and radius-rounding algebra. Natural ceiling lower bounds and asymptotic arithmetic-cost accounting are explained in the manuscript. |
| Lemma 7, distorted distances | `clip_error`, `absolute_to_relative`, `log_distance_distortion` | Exact clipping and exponential/logarithmic inequalities, including the estimated-short-distance direction. |
| General finite probability background | `finite_chebyshev`, `finite_mixture_event_bound` and supporting lemmas | Weighted finite laws, union bounds, and conditioning as a literal finite mixture. |

## Explicit boundaries

1. **CTMC realization.** The Lean project does not define the infinite sequence-valued jump process, its nonexplosion, its branching-prefix law, or its pushforward to the finite experiment. The manuscript proves the model-level steps using standard branching-process facts. The finite target does not assume its conclusion, but it does receive the required moments and conditional homology-state identities as hypotheses.
2. **State-law realization.** The correspondence between a fixed indel history and independent fresh inserted states/independent substitution lineages is proved in prose. The finite algebra starts from the resulting moments and zero centered cross moments.
3. **Published reconstruction.** The Daskalakis–Mossel–Roch distorted-metric theorem and the ordinary chord-depth bound are cited mathematical background. There is no Lean tree-assembly implementation or encoded graph theorem here.
4. **Program refinement and complexity.** The rational calculator is checked against the statistic, but is not extracted from Lean. Its exact code and bit-level cost are not formalized.

The submission is therefore a verifiable draft of the finite proof certificates. It is not a complete formal proof of every model-level statement in the manuscript. The remaining bridges are named rather than replaced by axioms or admitted lemmas.
