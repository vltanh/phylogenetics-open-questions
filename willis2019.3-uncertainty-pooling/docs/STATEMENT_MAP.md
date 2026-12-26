# Paper–Lean statement map

Date: 29 November 2026. **Source-reviewed, uncompiled.** Namespace below is `UncertaintyPooling`; Palomar exports the same signatures in `UncertaintyPoolingChallenge`.

## Exact mathematical model

`AtomicLaw A R` is an actual finite probability law: nonnegative atom weights sum to one, each atom has a ray and a nonnegative radius. Multiple labels at radius zero represent the same spider point in every displayed distance and risk. `atomicRisk` uses the explicit squared spider distance. `AtomicSummary` means that the reported point minimizes this actual risk and its minimum value is the reported variance. `AtomicPoolMean` minimizes the actual weighted sum of study risks, with nonnegative normalized weights supplied in every actual-law headline theorem.

`Moments R` stores nonnegative radial ray moments, second radial moment `Q`, the inequality `M² ≤ Q`, and the necessary zero condition `M = 0 → Q = 0`. `Compatible` records the quadratic mean criterion and the exact variance relation `Q = r² + v`. These are connected to actual finite laws by proved identities and minimization equivalences; the desired output mean is not smuggled into moment feasibility.

`TwoSupported` gives an explicit two-coordinate representation of a moment vector. `ThreeAtomic` says that all weights indexed by `some k` vanish except possibly on two indices; the separate `none` index is the origin in the constructed law. `three_atomic_card` proves that the number of nonzero-weight indices is at most three. No support-size claim is inferred only from the cardinality of a convenient index type.

## Numbered statements

| Paper statement | Exact targets and proof route | Scope |
| --- | --- | --- |
| Theorem 1, sharp identification | `sharp_three_atom_identification`, `three_atomic_card`; `sharp_atomic_identification`, `arbitrary_atomic_bounds`, `atomic_no_ray_flip`, `atomic_origin_identified`; uniqueness of a positive upper score from `upper_pool_valid` | All finite supports for necessity; explicit sparse atomic witnesses for every point; at least three rays; normalized nonnegative weights |
| Lemma 2, finite moment feasibility | `atomic_moment_feasible`, `realize_moments` (stronger support-preserving construction `realize_moments_with_support`) | Actual finite laws in both directions; generic realization uses one possible atom per ray plus the origin |
| Lemma 3, one-study interval | `one_study_score_bounds`, `attain_one_study_score_sparse`; `realize_two_supported` | Complete interval, including a positive-variance origin mean and target score zero; full mean/variance compatibility |
| Theorem 4, universal information | `universal_pooling_iff_folded`, `point_moments` | Equality of folded vectors iff all mixture mean criteria agree against all feasible testers and weights; point tester has second moment exactly its radius squared; finite-law interpretation follows from realization and risk bridges |
| Theorem 5, sharp score stability | `score_lipschitz`, `score_lipschitz_sharp` | Both score vectors are valid; origins, same rays, and different rays; constant one |
| Corollary 6, calibrated transfer | `confidence_transfer` | A probability measure and a supplied simultaneous score-event bound; event inclusion proves coverage. No estimation or calibration procedure is assumed correct automatically |
| Corollary 7, products | `product_sharp_intervals`, `product_risk_minimum`, `product_score_bound`, together with `origin_is_identified` for unresolved factors | A dependent family of page types `R : F → Type*`, so different factors may have different page counts. Per-factor variances; coordinate minima and errors. Observed-coordinate independence is not assumed |

The unnumbered two-page distinction is proved by `line_summary_exact`. The unnumbered linear-work formula is a direct accumulation algorithm in `checks/pooling.py`, not a formalized cost model. The concrete same-summary counterexample is calculated in the manuscript and checked from the actual atoms in `checks/verify.py`; it is illustrative evidence, not an additional general theorem.

## Bridges and external boundaries

- `atomic_risk_formula` expands actual squared distances. `mean_iff_risk_minimum` proves both directions of the quadratic criterion. `atomic_summary_iff_compatible` connects exactly the reported mean and variance to moments. `atomic_pool_mean_iff_score` derives pooled minimization using the explicit normalization `∑ᵢ wᵢ = 1`.
- `product_risk_minimum` formalizes separation of a finite sum of marginal quadratic risks. `product_sharp_intervals` characterizes all compatible marginal moment arrays. Realizing each marginal is proved; taking their elementary finite product is the explicit mathematical construction used in the paper. A general product-measure library construction is not claimed.
- The BHV common-edge/product isometry and the identification of independent degree-four resolutions with tripod factors are cited background. The exact split checker supplies concrete increasing-size compatibility certificates. Lean does not reconstruct BHV tree space.
- All numbered actual-law results are finite-support. The inequalities and risk identity extend analytically to finite-second-moment laws; formalizing the complete integration bridge remains a checkpoint. This is a formalization boundary, not evidence of a failure for non-atomic laws.
- The probability transfer assumes calibration; it does not turn an uncertainty law into a frequentist sampling model, assign a level to an identified set, or assert coverage from summary variances alone.

## Export and replay integrity

The 27 exported target signatures are extracted from the implementation sources. Challenge is Mathlib plus byte-identical canonical definitions (with only a namespace change) and these target holes. Solution concatenates all eight modules in dependency order with the same namespace change. It imports only Mathlib; it neither imports Challenge nor uses the implementation namespace. The comparator configuration names exactly those 27 declarations. Static checks verify all these correspondences and the official metadata schema. They do not execute Lean, Comparator, or NanoDa.
