# Paper and Lean correspondence

Lean compares marginal calls for arbitrary nonnegative nonzero messages and computes correlations of a finite CFN law. It classifies interior attachments from explicit path arrays with nonnegative overlaps and positive total weight on each side. The interval result is conditional on simultaneous enclosures. The tree reduction, Hoeffding coverage and numerical implementation are separate arguments.

| Paper statement | Lean declarations | Exact meaning / hypotheses |
|---|---|---|
| Lemma 1, descendant likelihood bounds | `message_bounds` | Algebraic message bound with `pc≤1/2`, arbitrary nonnegative `H : Bool → ℝ`. Bounds are `pc * sum H` and `(1−pc) * sum H`. |
| Theorem 2, strict copying | `dominant_leaf` | `pa,pb,pc∈(0,1/2)`, nonnegative `H`, `sum H>0`, and strict product inequality. Gives strict likelihood comparison for all observed bits `a,b`. |
| Theorem 2, sharpness over messages | `extreme_likelihoods`, `dominance_iff` | Opposite leaf observation and a message supported on the opposite root bit attain the two product bounds. Uniform strict likelihood dominance over all nonnegative nonzero messages is equivalent to the product inequality. The extreme message is the indicator vector at an observed third leaf. |
| Theorem 2, actual CFN distribution | `mass_total`, `mass_nonnegative` | A uniform root sign plus four independent Bernoulli flips is represented on `Bool⁵`. Total mass is one. Mass is nonnegative when the four probabilities are in `[0,1]`. |
| Theorem 2, actual correlations | `actual_correlations` | Finite expectation under those atom masses gives the three products of edge contrasts, including cancellation of shared flips. |
| Theorem 2, metric distances | `actual_path_distances` | Substitute `flipProb x=(1−exp(−2x))/2` and apply `corrDistance c=−log c/2`. The three distances are `t+p`, `b+s+p`, `b+s+t`. |
| Theorem 2, wrong edge beats true | `strict_wrong_edge` | Substituting these distances and the copied endpoint into `oldScore` gives `p+t` and `p`. The inequality `t>0` gives strict reversal. |
| Theorem 2, nonempty short-edge family | `rational_copying_example` | Exact rational verification for split probabilities `1/200`, composite `199/20000`, and other incident probabilities `1/10`. |
| Lemma 3, positive calibration | `weightedCorr_pos` (library helper) | Finite nonnegative weights with at least one positive entry give a strictly positive sum of weighted exponentials. |
| Lemma 3(a), separating path | `calibrated_shift` | Observed length array is a common real shift of the stem array. Weighted, calibrated log distance equals the shift. |
| Lemma 3(b), nonseparating bound | `calibrated_le` | Every observed length is at most common shift plus its stem length. The calibrated distance is at most that shift. |
| Theorem 4, inside case | `inside_exact` | For the left and right arrays `p+s+ai` and `p+L−s+bj`, the returned foot is `s` and pendant value is `p`. |
| Theorem 4, left and right cases | `left_excluded`, `right_excluded` | Explicit overlap arrays of nonnegative reals. The left region gives foot `≤0`, right region gives foot `≥L`. |
| Theorem 4, exact classification | `interior_iff` | The three explicit array cases, positive/nonnegative weight conditions, nonnegative overlaps, and `0<s<L` imply strict interior foot iff the region constructor is `inside`. |
| Lemma 5, log intervals | `calibrated_interval` | `alpha>0`, `0<lo≤c≤hi`, division and log preserve order before multiplication by `−1/2` reverses it. |
| Theorem 6, foot interval | `foot_enclosure` | Arbitrary simultaneous enclosures of the two calibrated real distances imply the conservative foot enclosure. No stochastic assumptions. |
| Theorem 6, sound certificate | `certified_region` | Same local-array hypotheses as Theorem 4, plus a foot enclosure wholly inside `(0,L)`, imply region `inside`. |
| Theorem 6, deterministic margin | `margin_recovery` | If `abs(xhat−x)≤eps`, `eps≥0`, and `2eps<x<L−2eps`, then `eps<xhat<L−eps`. |
| Bounded observation used for Hoeffding | `soft_bounded` | A finite convex combination of reals in `[-1,1]` remains in `[-1,1]`. |

## What the definitions mean

`transition`, `message`, and `rootLike` are the usual two-state symmetric edge kernel, a finite likelihood message, and the root likelihood with two observed neighboring leaves. `bitMass`, `mass`, and `expectation` describe an explicit finite probability law. `stateA`, `stateB`, and `stateQ` are products of the root sign and the appropriate edge-flip signs.

`GoodWeights` is the conjunction of pointwise nonnegativity and existence of a strictly positive weight. `weightedCorr` is the finite weighted exponential sum. `calibrated` divides such a query sum by the backbone sum and applies the CFN log transform.

`Region` has three constructors. `leftDistances` and `rightDistances` explicitly give the metric path-overlap arrays in the paper. Their formulas express how paths overlap. The entire classification follows from finite sums, exponential monotonicity, and those path formulas.

## Model interpretation

A finite descendant subtree supplies a nonnegative likelihood message by summing products of transition probabilities. Independent edge flips on a path multiply their contrasts. Common flips cancel in the product of endpoint signs. In the obstruction, the finite law and its correlations are explicit Lean targets.

On a tree the two paths from a common vertex share a prefix. Removing twice its length gives the distance between their endpoints. The Lean model takes these overlap arrays as input. The [verification notes](VERIFICATION.md) describe the numerical interpretation of the interval bounds.
