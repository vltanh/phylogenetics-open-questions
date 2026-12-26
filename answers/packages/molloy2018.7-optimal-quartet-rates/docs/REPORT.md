# Statement and proof correspondence

Lean verifies the sign-pattern identities given the moments, testing inequalities, the limiting exponent given the risk bounds, rate optimization, linked-law inequalities, conditional parsimony advantage and strict voting improvement under explicit probability hypotheses. The manuscript derives the coalescent moments, reduction to finite tests, tilted variance, exchangeable mixture, full support and limits under integration. Simulation results are checked by executable code.

| Paper | Library | Declaration |
|---|---|---|
| Lemma 1 | [Moments](../lean/OptimalQuartetRates/Moments.lean) | `pattern_classes` |
| Lemma 1 | [Moments](../lean/OptimalQuartetRates/Moments.lean) | `split_signal` |
| Lemma 1 | [Moments](../lean/OptimalQuartetRates/Moments.lean) | `fourth_simple` |
| Theorem 2 | [Moments](../lean/OptimalQuartetRates/Moments.lean) | `swapped_affinity` |
| Theorem 2 | [Moments](../lean/OptimalQuartetRates/Moments.lean) | `fourth_slope` |
| Theorem 2 | [Moments](../lean/OptimalQuartetRates/Moments.lean) | `conserved_slopes` |
| Theorem 3 | [Upper](../lean/OptimalQuartetRates/Upper.lean) | `rivalFormula` |
| Theorem 3 | [Upper](../lean/OptimalQuartetRates/Upper.lean) | `rateControl` |
| Theorem 3 | [Upper](../lean/OptimalQuartetRates/Upper.lean) | `upperFast` |
| Theorem 3 | [Upper](../lean/OptimalQuartetRates/Upper.lean) | `upperSlow` |
| Theorem 3 | [Compact](../lean/OptimalQuartetRates/Compact.lean) | `rateInterval` |
| Theorem 3 | [Compact](../lean/OptimalQuartetRates/Compact.lean) | `exponentContinuous` |
| Theorem 3 | [Compact](../lean/OptimalQuartetRates/Compact.lean) | `finiteMaximum` |
| Theorem 2 | [Conserved](../lean/OptimalQuartetRates/Conserved.lean) | `conserved_expansion` |
| Theorem 2 | [Conserved](../lean/OptimalQuartetRates/Conserved.lean) | `conserved_extension` |
| Theorem 2 | [Conserved](../lean/OptimalQuartetRates/Conserved.lean) | `conserved_limit` |
| Theorem 2 | [Conserved](../lean/OptimalQuartetRates/Conserved.lean) | `conserved_increasing` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `rateDenominator_pos` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `coefficient_pos` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `exp_le_heightTerm` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `heightTerm_pos` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `heightTerm_hasDerivAt` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `heightTerm_deriv_pos` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `heightTerm_strictMono` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `heightTerm_deriv_strictMono` |
| Theorem 3 | [Height](../lean/OptimalQuartetRates/Height.lean) | `heightTerm_increases` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_hasDerivAt` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_continuous` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_deriv_strictMono` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_deriv_increases` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_convex` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_small` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_large` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `rateDenominator_stationary` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `coefficient_maximizer` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `unique_short_edge_optimum` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `optima_decrease` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `coefficient_unimodal` |
| Theorem 3 | [Convex](../lean/OptimalQuartetRates/Convex.lean) | `optimal_value_decreases` |
| Theorem 2 | [Short](../lean/OptimalQuartetRates/Short.lean) | `scaled_exponent` |
| Theorem 3 | [Short](../lean/OptimalQuartetRates/Short.lean) | `joint_short` |
| Theorem 3 | [Short](../lean/OptimalQuartetRates/Short.lean) | `short_edge_limit` |
| Theorem 2 | [Short](../lean/OptimalQuartetRates/Short.lean) | `high_rate_limit` |
| Theorem 3 | [Argmax](../lean/OptimalQuartetRates/Argmax.lean) | `finite_edge_optima_converge` |
| Proposition 4 | [Linked](../lean/OptimalQuartetRates/Linked.lean) | `common_component` |
| Proposition 4 | [Linked](../lean/OptimalQuartetRates/Linked.lean) | `quadratic_affinity` |
| Proposition 4 | [Linked](../lean/OptimalQuartetRates/Linked.lean) | `exact_oracle_bound` |
| Proposition 4 | [Linked](../lean/OptimalQuartetRates/Linked.lean) | `linked_ceiling` |
| Proposition 4 | [Linked](../lean/OptimalQuartetRates/Linked.lean) | `linked_projection` |
| Proposition 4 | [Linked](../lean/OptimalQuartetRates/Linked.lean) | `linked_quadratic` |
| Theorem 2 | [Testing](../lean/OptimalQuartetRates/Testing.lean) | `binary_lower` |
| Theorem 2 | [Testing](../lean/OptimalQuartetRates/Testing.lean) | `test_upper` |
| Theorem 2 | [Testing](../lean/OptimalQuartetRates/Testing.lean) | `product_affinity` |
| Theorem 2 | [Testing](../lean/OptimalQuartetRates/Testing.lean) | `tilted_identity` |
| Theorem 2 | [Testing](../lean/OptimalQuartetRates/Testing.lean) | `tilted_lower` |
| Theorem 2 | [Testing](../lean/OptimalQuartetRates/Testing.lean) | `tilted_moment_lower` |
| Theorem 2 | [Tilt](../lean/OptimalQuartetRates/Tilt.lean) | `tilt_limit` |
| Theorem 5 | [Clock](../lean/OptimalQuartetRates/Clock.lean) | `conditionalGap` |
| Theorem 5 | [Clock](../lean/OptimalQuartetRates/Clock.lean) | `clockPairs` |
| Theorem 5 | [Clock](../lean/OptimalQuartetRates/Clock.lean) | `geneEndpointComparison` |
| Theorem 5 | [Swap](../lean/OptimalQuartetRates/Swap.lean) | `swap_contrast` |
| Theorem 5 | [Swap](../lean/OptimalQuartetRates/Swap.lean) | `word_contrast` |
| Theorem 5 | [Swap](../lean/OptimalQuartetRates/Swap.lean) | `word_weight` |
| Theorem 5 | [Swap](../lean/OptimalQuartetRates/Swap.lean) | `vote_contrast` |
| Theorem 5 | [Swap](../lean/OptimalQuartetRates/Swap.lean) | `mixture_contrast` |
| Theorem 5 | [Vote](../lean/OptimalQuartetRates/Vote.lean) | `win_bounds` |
| Theorem 5 | [Vote](../lean/OptimalQuartetRates/Vote.lean) | `win_dominates` |
| Theorem 5 | [Vote](../lean/OptimalQuartetRates/Vote.lean) | `win_pivotal` |
| Theorem 5 | [Vote](../lean/OptimalQuartetRates/Vote.lean) | `vote_monotone` |
| Theorem 5 | [Vote](../lean/OptimalQuartetRates/Vote.lean) | `vote_improves` |
| Theorem 5 | [Direct](../lean/OptimalQuartetRates/Direct.lean) | `parsimony_advantage` |
| Theorem 5 | [Direct](../lean/OptimalQuartetRates/Direct.lean) | `rate_replacement` |

## Direct inference

The input to `pattern_classes` is the even-moment representation. Lemma 1 derives it from the sign law, and the merger recursion in `verify.py` checks exact rational examples. `test_upper` bounds a likelihood comparison. `binary_lower` bounds equal-prior binary error. The paper takes the union over rivals and restricts the minimax problem to a pair. `tilted_moment_lower` uses an explicit second-moment bound. Independence and transposition symmetry give this hypothesis in Theorem 2. `tilt_limit` squeezes the normalized log risk.

`conserved_extension` extends the ratio from positive rates. `joint_short` permits the rate to vary with the edge length. `rateInterval` confines all near-maximizers above any fixed positive threshold on the scaled exponent. `finite_edge_optima_converge` uses compactness and uniqueness. The proof of strict convexity uses increasing derivatives of the height term. The integral in the paper expresses the same derivatives.

## Linked sites

`linked_projection` marginalizes over the other sites. `linked_quadratic` takes a lower bound for an entire alignment as input. In Proposition 4 this is the minimum terminal transition probability raised to the power $4k$. The common component and its weight come from the event of no early mergers. `exact_oracle_bound` bounds error on this event. The paper describes the decision achieving equality.

## Estimated genes

`clockPairs` orders the sums and products for each genealogy shape. `conditionalGap` gives the mass difference. `parsimony_advantage` applies the letter swap to the actual fair plurality probabilities on words with independent letters. In Theorem 5 the letters are the supported splits and a neutral class. Independence holds conditional on a genealogy. The manuscript integrates the strict conditional comparison over the early-merger event. `mixture_contrast` cancels the common exchangeable part for an antisymmetric contrast. `win_pivotal` gives the count configurations ensuring strict improvement. `rate_replacement` takes the positive signal, endpoint limits and positive pivotal mass as hypotheses. The theorem supplies them by conditioning, bounded convergence and independence of loci. Iterating the single replacement gives the subset comparison.

The experiment measures gene error against the realized genealogy. The function $g_k$ uses agreement with the species tree. These probabilities have different targets under incomplete lineage sorting.
