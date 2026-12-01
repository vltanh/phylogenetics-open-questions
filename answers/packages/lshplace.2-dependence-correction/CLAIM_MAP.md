# Paper–Lean claim map

**Status: source-reviewed, uncompiled.** All names in the table have the prefix `LSHDependence.` in the library and `LSHDependenceChallenge.` in both independent interfaces. The Challenge imports Mathlib alone. Its common definitions are copied byte-for-byte from `Defs.lean`; the theorem headers are copied byte-for-byte from their library statements. `lean/scripts/source_check.py` checks this correspondence.

| Paper statement | Lean declarations | Exact meaning / hypotheses |
| --- | --- | --- |
| Lemma 1: descendant likelihood bounds | `message_bounds` | Binary third-edge transition with `0≤pc≤1/2`; arbitrary nonnegative `H : Bool → ℝ`. Bounds are `pc * sum H` and `(1−pc) * sum H`. |
| Theorem 2: strict copying | `dominant_leaf` | `pa,pb,pc∈(0,1/2)`, nonnegative `H`, `sum H>0`, and strict product inequality. Gives strict likelihood comparison for all observed bits `a,b`. |
| Theorem 2: sharpness over messages | `extreme_likelihoods`, `dominance_iff` | Opposite leaf observation and a message supported on the opposite root bit attain the two product bounds. Uniform strict likelihood dominance over all nonnegative nonzero messages is equivalent to the product inequality. No realization of this boundary message by finite positive edges is asserted. |
| Theorem 2: actual CFN distribution | `mass_total`, `mass_nonnegative` | A uniform root sign plus four independent Bernoulli flips is represented on `Bool⁵`. Total mass is one; mass is nonnegative when the four probabilities are in `[0,1]`. |
| Theorem 2: actual correlations | `actual_correlations` | Finite expectation under those atom masses gives the three products of edge contrasts, including cancellation of shared flips. |
| Theorem 2: metric distances | `actual_path_distances` | Substitute `flipProb x=(1−exp(−2x))/2` and apply `corrDistance c=−log c/2`. The three distances are `t+p`, `b+s+p`, `b+s+t`. |
| Theorem 2: wrong edge beats true | `strict_wrong_edge` | Substituting these distances and the copied endpoint into `oldScore` gives `p+t` and `p`; `t>0` gives strict reversal. |
| Theorem 2: nonempty short-edge family | `rational_copying_example` | Exact rational verification for split probabilities `1/200`, composite `199/20000`, and other incident probabilities `1/10`. |
| Lemma 3: positive calibration | `weightedCorr_pos` (library helper) | Finite nonnegative weights with at least one positive entry give a strictly positive sum of weighted exponentials. |
| Lemma 3(a): separating path | `calibrated_shift` | Observed length array is a common real shift of the stem array. Weighted, calibrated log distance equals the shift. |
| Lemma 3(b): nonseparating bound | `calibrated_le` | Every observed length is at most common shift plus its stem length. The calibrated distance is at most that shift. |
| Theorem 4: inside case | `inside_exact` | Explicit left/right arrays `p+s+ai` and `p+L−s+bj`; the returned foot is `s` and pendant value is `p`. |
| Theorem 4: left and right cases | `left_excluded`, `right_excluded` | Explicit overlap arrays of nonnegative reals; left region gives foot `≤0`, right region gives foot `≥L`. |
| Theorem 4: exact classification | `interior_iff` | The three explicit array cases, positive/nonnegative weight conditions, nonnegative overlaps, and `0<s<L` imply strict interior foot iff the region constructor is `inside`. |
| Lemma 5: log intervals | `calibrated_interval` | `alpha>0`, `0<lo≤c≤hi`; division and log preserve order before multiplication by `−1/2` reverses it. |
| Theorem 6: foot interval | `foot_enclosure` | Arbitrary simultaneous enclosures of the two calibrated real distances imply the conservative foot enclosure. No stochastic assumptions. |
| Theorem 6: sound certificate | `certified_region` | Same local-array hypotheses as Theorem 4, plus a foot enclosure wholly inside `(0,L)`, imply region `inside`. |
| Theorem 6: deterministic margin | `margin_recovery` | If `abs(xhat−x)≤eps`, `eps≥0`, and `2eps<x<L−2eps`, then `eps<xhat<L−eps`. |
| Bounded observation used for Hoeffding | `soft_bounded` | A finite convex combination of reals in `[-1,1]` remains in `[-1,1]`. |

## What the definitions mean

`transition`, `message`, and `rootLike` are the usual two-state symmetric edge kernel, a finite likelihood message, and the root likelihood with two observed neighboring leaves. `bitMass`, `mass`, and `expectation` describe an explicit finite probability law. `stateA`, `stateB`, and `stateQ` are products of the root sign and the appropriate edge-flip signs. These are concrete states and probabilities, not abstract variables constrained to have the desired correlations.

`GoodWeights` is the conjunction of pointwise nonnegativity and existence of a strictly positive weight. `weightedCorr` is the finite weighted exponential sum. `calibrated` divides such a query sum by the backbone sum and applies the CFN log transform.

`Region` has three constructors. `leftDistances` and `rightDistances` explicitly give the metric path-overlap arrays in the paper. Their formulas express how paths overlap; they do not assume the classifier's output or assume which inequality it will satisfy. The entire classification follows from finite sums, exponential monotonicity, and those path formulas.

## Precise formalization boundary

The following parts of the paper are hand arguments or cited tools and are not claimed as Lean-verified results:

1. **Reduction from a graph to path-overlap arrays.** The paper explains uniqueness of paths and the common-prefix identity `d(r,i)=d(u,r)+d(u,i)−2*overlap`. The Lean theorem starts at these arrays. It does not build trees, encode an input Newick graph, or prove path uniqueness.
2. **All-size likelihood realization.** The likelihood-message theorem is uniform over every nonnegative nonzero vector. A finite positive-edge CFN descendant subtree supplies such a vector by summing positive transition products. The Lean file works directly with that vector rather than an inductive subtree representation.
3. **General CFN path correlation identity.** The obstruction's relevant finite law is explicitly enumerated in Lean. The general tree application uses the standard product-of-independent-flips argument, supplied in the paper's model, rather than a second general graph probability formalization. The admissibility `flipProb(t)∈[0,1/2)` for nonnegative finite lengths is an elementary model bridge used on paper, not a separately compared Lean lemma; `actual_path_distances` is an algebraic identity for all real inputs.
4. **Hoeffding and the union bound.** The bounded-observation lemma and deterministic interval consequences are in Lean. The probability inequality is cited, with independent sites required. Correlation across features is allowed.
5. **Complexity and numeric execution.** The message recurrence and `O(|V|+nm)` arithmetic count are hand/code arguments. The Python program is not extracted from Lean and its floating-point intervals are not outward rounded.

The paper presents these items separately from its six numbered finite-array/finite-probability statements. No claim of a completely formalized executable phylogenetic placement pipeline is made.

## What is not settled

The original `lshplace.2` question is broader than this CFN, known-backbone correction. Candidate completeness under LSH, empirical performance, estimated branch lengths/topology, adaptive weights, rate mixtures, and integration with the likelihood refinement remain open here. Ordinary endpoint-error indicator independence is insufficient for the old score, but the result does not invalidate stronger topological independence conditions already used in the authors' reconstruction work.
