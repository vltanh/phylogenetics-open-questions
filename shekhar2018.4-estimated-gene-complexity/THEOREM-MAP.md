# Paper / Lean alignment and proof boundary

**Partial; source-reviewed and uncompiled.** The full manuscript is a mathematical claim. The Palomar submission covers the precise core/conditional statements below. It is not a fully formalized MSC, CFN, NJ, or ASTRAL implementation.

| Paper result | Lean declarations | Exact coverage and interfaces |
| --- | --- | --- |
| Theorem 1: finite-sequence NJ–ASTRAL guarantee | `gene_budget`, `estimated_margin_from_budget`, `locus_budget`, with the lemmas below | Proves budget and probability-gap propagation. The model-specific error estimate, Hoeffding bound, and exact-MQSST correctness implication are explicit analytic/background inputs; the whole pipeline theorem is not a submitted Lean theorem. |
| Lemma 2: clock envelope | `clock_envelope`, `event_times_monotone`, `event_span_lower`, `root_suppression_lower` | Fully proves deterministic recurrence and span inequalities. Integrated-hazard MSC construction and assignment of each graph edge to an event span are manuscript model arguments. |
| Lemma 3: one clipped exponential | `clipped_clock_event_split`, `exponential_clipped_smallball` | Proves the event decomposition and scalar probability inequality from exact exponential lower/upper tails. `ExponentialMarginal` defines those tails; it does not assume the new small-ball conclusion. |
| Lemma 4: dependent minimum and height | `finite_union_bound`, `clock_event_rescale`, `joint_clock_smallball` | Proves the joint bound from Lemma 3 and the explicit generic `IndependentScaleTransfer` hypothesis. This hypothesis is ordinary conditioning/Fubini plus the exponential moment formula. Its instantiation by a continuous product measure is proved on paper, not in Lean. There is no independence assumption between the minimum and sum. |
| Lemma 5: Laplace bound | `weighted_geometric_identity`, `weighted_geometric_bound`, `gaussian_integer_bound`, `finite_laplace_bins` | Proves every finite-bin numerical majorant used in the manuscript. The passage from expectation to a countable partition and its monotone limit is an analytic interface. |
| Finite-sequence correlation tolerance | `clipped_product_lower` | Proves the clipping inequality. The CFN path-correlation identity, logarithm stability, Atteson safety radius, and independent-site Hoeffding inequality are background/analytic inputs, not postulated final conclusions. |
| Lemma 6: arbitrary-error margin | `arbitrary_error_margin`, `one_way_error_sharp`, `one_way_error_nonnegative` | Fully proves the exact three-label joint-mass inequality and an attaining family. It applies to arbitrary nonnegative masses, hence probability couplings after normalization. |
| Corollary 7: polynomial taxon dependence | `moment_product_telescope`, `moment_product_lt_three`, `moment_factor_compare` | Proves the telescope and factor comparison. The finite-product insertion into the explicit constant, binomial summation, and asymptotic notation are elementary manuscript consequences and are not separately submitted theorem claims. |

## Analytic interface: independent scaling

The only product-distribution interface in the joint small-ball statement is
`IndependentScaleTransfer`. For a fixed coordinate `i`, it says that a scalar bound
`P(min(E_i,1) exp(−s E_i) ≤ y) ≤ c y^α`, valid for all positive `y`, can be conditioned
on the other clocks. Its bound is multiplied by their exponential moment
`∏_{j ≠ i} λ_j/(λ_j − αs)`. It is quantified over every coefficient `c` and threshold;
it does not assert the joint small-ball theorem, the sequence error bound, or the
`f^−4` theorem.

The paper proves the interface using independence and the elementary exponential
moment integral. The current source does not contain the continuous product-measure
instantiation. This is an explicit remaining formalization task.

## No impossible support hypothesis

The exponential marginal is defined on the real sample space by its exact tails.
It does **not** require every real point to be positive. Negative points are handled
by the lower-tail event, whose mass at zero is zero. This prevents a vacuous
statement caused by an impossible pointwise support condition.

## Validation claims

- Challenge and Solution declarations are copied and checked verbatim.
- Shared definitions are copied verbatim by `sync_challenge_defs.py`.
- Static scans find no `sorry`, `admit`, new `axiom`, or `unsafe` declaration outside the Challenge.
- The Challenge has intentional holes for the comparator input.
- Source review is not elaboration, kernel checking, NanoDa validation, or Palomar acceptance. None of those has been run.
