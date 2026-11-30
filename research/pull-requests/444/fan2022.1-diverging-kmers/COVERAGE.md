# Exact paper–Lean correspondence

**Status: source-reviewed proof draft, uncompiled.** The statements below match
the manuscript. Textual matching does not establish elaboration or kernel validity.

## Definitions and sampling model

`FiniteLaw` contains explicit nonnegative weights summing to one. `pairIID` is
the product law of `(1 + ρ sign(x) sign(y))/4`; its normalization is proved.
`spectrum` is the actual histogram of overlapping words, `flow` the integer
prefix/suffix imbalance, and `decodedPair` the corrected count-only statistic.
`familyFailure` is the actual event of an ambiguous suffix or an inaccurate
clipped decoded estimate. Boundary ambiguity is proved equivalent to the absence
of a negative-flow word, making the failure flag a function of the counts.

The joint-law interface assumes equality of full-word marginals with
`uniformWordLaw` and `pairIID`. These are the stated sampling model, and are
satisfied by stationary iid CFN columns. They are not assumptions about moments,
covariance, estimator correctness, risk or consistency. Correlation between
different leaf pairs remains unrestricted.

The independent Challenge imports only Mathlib. It copies the complete core
definitions plus 23 exact construction blocks. These include elementary proofs
needed to construct normalized laws; they include no target statistical
conclusion. The Solution imports `DivergingKmers.Growth` and never imports the
Challenge. `lean/scripts/check_alignment.py` compares all copied blocks and all
15 target signatures exactly.

## Theorem map

| Paper statement | Lean declarations | Coverage |
| --- | --- | --- |
| Lemma 2, endpoint flow | `spectrum_flow`, `negative_flow_iff`, `zero_flow_iff` | Actual word histogram telescopes to the two endpoint indicators |
| Lemma 2, corrected features | `recovered_feature_eq`, `decodedLagFeature_eq`, `decodedPair_eq_actual` | Actual count-only decoder equals the finite lag statistic on its success event |
| Lemma 2, abstention is observable | `boundaryCollision_iff_no_negative_flow` | Exact equivalence with a test on the spectrum |
| Lemma 2, collision probability | `periodic_card`, `uniform_periodic_mass`, `uniform_boundary_mass` | Bijection with the initial free period; exact mass, including overlapping endpoints |
| Equation (7), sign moments | `iid_character_moment`, `iid_four_character_moment` | Derived from the normalized finite product law |
| Lemma 3, four-edge cases | `edge_match_same`, `edge_match_distinct`, `fiber_card_le_two`, `touch_count_le_four` | All positive lags and nonnegative starts; finite checks are not hypotheses |
| Lemma 4, mean/covariance | `covariance_diagonal_bound`, `covariance_distinct_bound`, `averaged_variance_bound` | All-size combinatorial bounds |
| Lemma 4, actual statistic | `actual_mean`, `actual_mean_square_identity`, `actual_mean_square_bound` | Explicit finite-sum expansion connects the combinatorial polynomial to the actual iid law |
| Theorem 1, per-pair risk | `decoded_pair_risk` | Actual decoder, actual product law, explicit boundary failure and tail bound |
| Theorem 1, all pairs | `simultaneous_nleaf_risk_clipped` | Exact `min 1` bound, leaf boundary counted once, all `choose(n,2)` pairs |
| Theorem 1, chosen parameters | `selected_parameters`, `riskBudget_selected` | `R=min(k−1,m/2)` and `L=m−R` satisfy the finite theorem and reproduce the displayed budget |
| Corollary 5, arbitrary divergence | `selectedR_tendsto_atTop`, `selectedL_tendsto_atTop`, `riskBudget_tendsto_zero` | Exact displayed budget vanishes for every `k_m→∞`, with no rate assumption |
| Corollary 5, actual convergence | `simultaneous_consistency` | Actual failure probabilities tend to zero under the explicit sampling law, by the proved bound and nonnegativity |
| Corollary 5, distances/topology/TV | Cited standard tree-metric and testing applications | Proved in prose from correlation consistency; not represented as new Lean theorems or axioms |
| Corollary 6, necessity | Fan–Legried–Roch Theorem 1 and an infinite fixed-k subsequence | Cited published impossibility; not a new formal lower-bound claim |

The `actual_mean` target states the mean of the averaged statistic; the proof
library also proves the individual lag-product means used in Lemma 4. Every
new central finite-probability and convergence assertion is represented by
proof source. Auxiliary lemmas outside the 15 public targets remain included
and covered by the future public-declaration axiom-audit script.

## Parameter translations and boundaries

The Lean endpoint length is `h=k−1`; the finite sample has `L+R=m` sites and
lags are indexed by `Fin R`, with actual lag `r.val+1`. The finite theorem is
slightly more general than the selected parameters: it permits every
`0<R≤h<L+R` with `L>0`. The selector lemmas give the manuscript's special case.

`simultaneous_consistency` allows changing finite sample spaces and correlation
parameters with the index. The paper uses its fixed-tree specialization. Initial
indices with `k<2` or `m<2` can be discarded in an asymptotic statement.

Three standard background interfaces are disclosed:

1. A stationary CFN tree gives the explicit iid uniform/pair-correlated word
   marginals. The graph generative model is not separately encoded in Lean.
2. Positive tree metrics identify the unrooted topology; a clock identifies the
   rooted topology, and separated consistent estimates give TV separation.
3. The published fixed-k obstruction supplies necessity. The new development
   does not reprove that literature result.

None is inserted as an additional Lean axiom, and none is hidden in a hypothesis
that assumes the advertised statistical conclusion.

## Verification meaning

Implementation/Solution proof holes and added axioms: zero by source scan.
Intentional Challenge targets: 15. Definitions and target signatures: identical
by the supplied source checker. Metadata: official v0.4 schema validation.
Elaboration, compiled axiom dependencies, Lean kernel replay, Comparator and
NanoDa: **not run**. The package is prepared for those next validation steps.
