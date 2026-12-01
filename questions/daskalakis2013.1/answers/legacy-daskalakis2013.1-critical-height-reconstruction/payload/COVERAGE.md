# Paper–Lean correspondence

All listed Lean proofs are **source-reviewed, uncompiled drafts**. Static matching is not kernel verification. The independent packet has 43 exact target signatures and copies all fixed model definitions.

| Paper statement or step | Lean declarations | Exact scope |
|---|---|---|
| Critical length generator | `generator_first`, `generator_second` | Literal generator on the first two coordinate polynomials. |
| Prefix variance estimates | `prefix_variance_bound`, `root_prefix_variance_bound` | Bounds the displayed critical moment formula; does not construct the CTMC that realizes it. |
| Equation (3), availability | `root_tail`, `discrete_root_tail` | Derives the union tail from actual finite or convergent infinite-support centered second moments. |
| Lemma 3, endpoints | `endpoint_tail`, `discrete_endpoint_tail` | Derives the endpoint error probability, including deterministic mean shifts and the index count. |
| Lemma 4, homology geometry | `homology_sandwich`, `homology_card_sandwich`, `survival_deviation` | Actual finite surviving-site sets and order-preserving prefix/rank maps; both inclusions and count error. |
| Lemma 4, survival tail | `survival_tail`, `discrete_survival_tail` | Finite or infinite-support interval-count laws; derives the union tail from their second moments. |
| Lemma 5, separated blocks | `enlarged_intervals_disjoint` | Deterministic disjointness of enlarged ancestral intervals. It does not itself identify the physical conditional law. |
| Lemma 5 and Theorem 8, actual site law | `markov_pair_cross_moment`, `markov_block_moments` | The literal normalized ancestor/two-descendant kernel law has the claimed marginal moments and homolog covariance. Fresh unpaired sites are independent stationary draws. |
| Theorem 8, iid block moments | `independent_block_moments`, `fourth_moment_recurrence`, `fourth_moment_bound`, `block_product_variance` | Induction over an actual finite product law derives both means, both second/fourth moments and the mixed first moment. No block moments are assumed. |
| Theorem 8, independent retained blocks | `mean_tensor_product`, `tensor_centered_cross_zero`, `centered_sum_moment`, `average_moment_bound`, `retained_estimator_moments` | Tensor expectations factor; centered cross moments are derived; the actual average has its stated exact mean and second moment at most `C/B`. |
| Theorem 8, observed letters only | `mean_map`, `retained_observed_moments`, `projected_retained_moments` | Ancestor coordinates are integrated out by a concrete finite pushforward. Any joint state law with that observed marginal inherits the derived estimator moments. |
| Conditional bias | `average_bias` | Derives the bias from per-block homology-count error. The strongest risk target obtains that error from the inner/outer survival sandwich. |
| Theorem 6, original finite certificate | `finite_reconstruction_certificate` | Retained as a general finite probability lemma with conditional output-moment hypotheses. The newer target below discharges those hypotheses. |
| Theorem 9, infinite-support history layer | `discrete_chebyshev`, `discrete_mixture_event_bound`, `discrete_reconstruction_certificate` | Nonnegative real history weights with `HasSum 1`; state spaces may depend on history. Moment bounds include convergence, so a divergent real `tsum` cannot masquerade as zero variance. |
| Theorem 9, marked risk certificate | `marked_reconstruction_certificate` | Derives all four risk terms using the actual Markov marking experiment, deterministic inner/outer count sandwich, and explicit global-law projection equality. Conditional bias and variance are conclusions, not hypotheses. Dependence across leaf pairs is unrestricted. |
| Theorem 1, sampling parameters | `four_term_budget`, `floor_radius`, `bias_budget`, `design_budget` | Scalar budget and radius-rounding algebra. Natural ceiling estimates and asymptotic cost accounting remain in prose. |
| Lemma 7, distorted distances | `clip_error`, `absolute_to_relative`, `log_distance_distortion` | Clipping and exponential/logarithmic conversion, including the estimated-short-distance direction. |
| General finite probability | `finite_chebyshev`, `finite_mixture_event_bound` | Actual weighted laws, union bounds and finite conditioning. |

## What the continuation closed

The earlier package started its conditional calculation from assumed site/block moments and zero cross moments. It now normalizes the actual finite Markov and product laws and derives those identities. The risk theorem is connected to these laws through an observed-state pushforward, so no artificial ancestral mark is read by the estimator. The outer history law no longer requires finite support, and its conditional state space can vary with history. This accommodates unbounded critical family counts without truncation.

## Exact remaining interfaces

1. **CTMC and history law.** Lean does not construct the sequence-valued jump process, prove nonexplosion, or derive its critical prefix moments. These are standard branching-process background in the manuscript. The countable certificate accepts their actual convergent moment bounds explicitly.
2. **Global observed-state projection.** The strongest target assumes a concrete equality between the observed pairwise pushforward of the global conditional state law and the constructed finite marking law. The paper's indel-conditioning argument identifies this law, but the construction from the CTMC is not encoded. Deterministic homology geometry is proved separately; its realization on the global history descriptor also remains to be instantiated. No custom axiom or admitted lemma hides either step.
3. **Why a countable descriptor is plausible.** It stores finite birth/deletion genealogies, site identities and integer counts. Continuous event times can be integrated out because fresh sites are stationary and original homologues traverse deterministic full post-MRCA paths. Missing-prefix auxiliary counts can be set to their deterministic centers; existing unbounded counts are not clipped. This reduction is explained in the manuscript, not claimed as a formal construction.
4. **Published reconstruction and implementation.** The Daskalakis–Mossel–Roch graph theorem, chord-depth argument, natural ceiling asymptotics and arithmetic-cost accounting are not encoded. The rational calculator implements the statistic but is not extracted from Lean.

The package is consequently a stronger formal research checkpoint, not a complete formal proof of every model-level statement in the manuscript.
