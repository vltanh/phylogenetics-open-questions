# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves the Brownian cost ordering, the conditional likelihood metric and its repeated-value criterion, the count comparisons, the fixed and profiled reversals, and the loss bound for every stochastic rule on ordered observations. The profiled bound uses an unknown initial count at root age three and a known count at age two. The paper derives the contrast model and interprets the finite likelihoods as probabilities. The counterexample rules out a uniformly best frequency distance in any class containing the proposed Cavalli-Sforza–Edwards and Kurczynski choices with uniform tie breaking. It uses equal topology priors, population counts and a rooted clock. The rule must be shared across experiments. Model-specific rankings and unrestricted nuisance profiling are separate questions.

## Argument

Cancellation of the common marginal product leaves a pair likelihood ratio. Radical signs are checked before squaring. Integer transition powers give a common likelihood denominator for the profile maxima. For any real probability vector the weighted sum of the joint rewards is at most their maximum. Kernel evaluation compares this optimum with the separate benchmarks and verifies equality of the fixed and profiled winner sets in the specified experiments.

## Manuscript and proofs

| Manuscript | Lean results | Mathematical content |
|---|---|---|
| Section 1 | `quadratic_identity`, `closest_pair` | The coefficient of the sister distance is strictly positive for resolved ages. |
| Theorem 1 | `exact_factor`, `independent_loci`, `offdiag_range`, `metric_properties`, `distinct_winners`, `forced_pair`, `all_equal`, `universal_metric_iff` | Positive marginal support, a symmetric nonnegative sister law, a bounded metric and the exact criterion for selecting an ML winner on every triplet. |
| Theorem 2 | `radical_order`, `affinity_formula`, `chord_order`, `kur_frequency` | Exact ordering of the chord scores and frequency normalization of the Kurczynski statistic. |
| Theorem 2 | `same_count_obstruction`, `four_reduction`, `success_reversal`, `agreement_reversal`, `profiled_reversal` | Likelihood obstruction at (1, 2, 2), exact risk differences for six copies and rational intervals for the fourteen-copy profile. |
| Theorem 3 | `limit_policy`, `benchmark_gap`, `no_uniform_rule` | An upper bound on pooled rewards and a loss of at least half the gap in some experiment for any shared decision rule. |
| Theorem 3 | `nuisance_sets`, `profiled_rule` | Pointwise equality of the designated ML sets gives the same bound for profiled agreement. |

The [real-valued inequality](../lean/DriftDistance/Policy.lean) uses nonnegative weights summing to one. The [finite comparison](../lean/DriftDistance/Choice.lean) sums rational rewards over ordered observations. The [profile identities](../lean/DriftDistance/Nuisance.lean) compare whole sets of winners, so membership includes exact ties. The full initial-count profile applies to the older root and the fixed-count profile to the younger root.

The [Python calculation](../checks/verify.py) computes the ordered likelihoods from rational transition probabilities. It checks total mass, the observations contributing to the pooled gap and the profiled winner sets. Separate checks use rational enclosures for radical comparisons and sorted observations for the larger profile experiment. The formal profile [calculation](../lean/DriftDistance/Slices.lean) partitions ordered observations by the first count.
