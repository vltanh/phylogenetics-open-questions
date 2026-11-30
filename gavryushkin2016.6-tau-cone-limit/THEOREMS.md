# Manuscript–Lean correspondence

All declarations below are **source-reviewed drafts, not compiled theorems**. Canonical namespace: `TauCone`; independent Palomar replay namespace: `TauConeChallenge`. The 35 comparator targets have literally identical interfaces in the canonical development, Challenge and replay; the definitions are copied exactly, changing only the namespace.

## Numbered results

| Paper result or proof step | Lean declarations | Exact scope |
|---|---|---|
| Theorem 1 finite bound | `expected_mass`, `balanced_failure_bound` | Integrates the actual order-based `failure` certificate. Event-expectation bounds and peripheral first moments are explicit assumptions. `expected_mass` obtains the latter from coordinate moments. |
| Theorem 1 valid rank choice | `rate_choice_valid` | Natural-number inequalities: `r ≥ 2` and `n ≥ r²+2` imply `2r ≤ n`. |
| Theorem 1 quantitative rate | `finite_bound_rate`, `cone_probability_modulus` | Exact real arithmetic for the displayed `B(n,r)`, yielding `12/r`. |
| Theorem 1 limit | `cone_probability_tendsto_one` | A probability sequence bounded above by one and satisfying the preceding finite bound converges to one; explicit epsilon–N proof. |
| Lemma 2 survival product | `survival_formula`, `survival_unique` | Solves the exact constant conditional pair-merger hazard recurrence for `k ≥ 2`. Uniform-history identification is the standard counting input explained in the paper. |
| Lemma 2 cherry tail | `cherry_tail_formula` | `1−survival(k,t)=a(k+t,k)` for all natural `t` and `k ≥ 2`. The prose observation at `k=1` is separate. |
| Lemma 3 polynomial identity | `phi_collapse_identity`, `phi_collapse` | Exact identity and inequality on `0 ≤ u ≤ 1`, with positive block sizes encoded as excess plus one. |
| Lemma 3 contraction of all blocks | `block_product_bound` | All finite lists of nonnegative block excesses; induction, no fixed-size restriction. |
| Lemma 3 integration | `integral_phi`, `integral_block_product_bound` | Actual interval integrals over `[0,1]`. |
| Lemma 3 root probability inequality | `root_cut_bound` | The actual root-colouring integral, conditioned nonconstant, is bounded by `b(n,k)`. Identifying that integral with uniform-history root refinement uses the explicit history count on paper. |
| Lemma 3 equality construction | `root_cut_sharp` | One block of excess `k`, all remaining blocks singletons. |
| Peripheral-rank description | `peripheral_mem_iff`, `peripheral_card` | Membership and cardinality `2k−3` under the paper's exact integer constraints. |
| Lemma 4 central incompatibility | `central_incompatible`, `compatible_peripheral` | Actual equivalence-relation refinement, arbitrary monotone chains, and the four stated non-refinement conditions. |
| Lemma 4 no common nontrivial partition | `good_no_common` | Equality of any opposite nontrivial partition is impossible under the certificate. |
| Lemma 5 cone certificate | `peripheral_certificate` | Proves every cross-compatible finite subset satisfies the exact normalized Owen–Provan inequality. The metric interpretation is cited background. |
| Theorem 6 pointwise step | `failure_domination` | The canonical indicator of `¬ConeTest` is at most the canonical four bad-event indicators plus peripheral mass. |
| Theorem 6 expectation bound | `expected_failure_general` | Actual measure-theoretic integration of the pointwise inequality; no independence among event or length variables is assumed. |
| Theorem 7 uniform moments | `uniform_square_mean`, `uniform_square_variance` | Actual interval integrals of `X²` and `(X²−1/3)²` over `[0,1]`. |
| Theorem 7 signed-sum variance | `centered_linear_variance` | Exact finite variance identity from stated integrable centered cross moments. Independence of the product uniform law supplies zero cross moments. |
| Theorem 7 normalization bridge | `normalized_raw`, `normalized_half_of_signed_nonneg` | Raw squared lengths with positive total are normalized; nonnegative signed mass implies peripheral mass at most one half. |
| Theorem 7 elementary Chebyshev step | `square_one_of_negative` | The pointwise scalar inequality `1 ≤ (x−a)²/a²` for `x<0<a`. |
| Theorem 7 cone domination | `cube_failure_domination` | Actual canonical failure is bounded by four event indicators plus the two centered-square certificates. |
| Theorem 7 finite cube bound | `expected_cube_failure` | Integrates the canonical raw-length certificate using explicit centered second moments `4(n−2)/45` around `(n+4−4k)/3`. |
| Theorem 7 integer choice and rate | `cube_choice_valid`, `cube_bound_linear_rate`, `cube_probability_linear_rate` | For every `n≥6`, `k=n/6+1` is valid and the new bound is at most `272/[5(n−1)]`. |


Canonical helpers `refines_trans`, `mass_nonneg`, `mass_mono`, `good_swap`, `block_product_continuous`, `singleton_excess_product`, `integrate_certificate`, `four_event_expectation`, and `normalized_mass` implement the intermediate steps. They are included with full proofs in the replay. The manuscript's unbalanced-moment limit follows immediately from its general inequality and vanishing terms; the separate Lean limit target records the explicit balanced finite-bound corollary.

## Mathematical inputs at the formal boundary

The canonical Lean files contain no custom axioms and no structure carrying the desired limit or desired probability bound as an assumed field. Individual theorems are modular implications with the following stated inputs:

1. **Published geometry.** Positive-coordinate cone geodesicity is equivalent to `ConeTest`; this is the Owen–Provan support-extension result as applied to the partition-chain orthant complex in Gavryushkin–Drummond. A shared positive axis makes the test fail and is preserved by the actual geodesic. Lean proves the weighted criterion and uses its mathematical interpretation; it does not build a CAT(0) path metric.
2. **Uniform-history model.** Histories are uniformly weighted maximal partition chains, equivalently independent uniform pair choices. The paper gives the history interleaving count and beta-colouring representation of the root law. Lean proves the survival recurrence's closed form and the explicit conditioned integral inequality. It does not construct a random genealogy and then prove that its conditional laws equal those expressions.
3. **Integration inputs.** `expected_failure_general` takes integrability and the sum of the four event expectations bounded by `2a+2b`. This input is supplied mathematically by Lemmas 2–3 and independence of the marginal histories. `four_event_expectation` records the linear combination with no independence among those events.
4. **Moment inputs.** `balanced_failure_bound` takes expected peripheral masses; `expected_mass` turns equal one-coordinate expectations into these values. Uniform cube exchangeability and normalization give the paper's moment hypothesis. The formalization does not construct the continuous uniform cube sampling law. Theorem 7 additionally uses the explicit raw squared-coordinate centered moments. The one-coordinate integrals and generic finite variance expansion are proved; independent-product cross-moment factorization is the conventional probability input. The null all-zero vectors (indeed all boundary faces) are removed from the sample space, so each formal outcome has positive total raw mass without changing the law or any moment.
5. **Probability interpretation.** The integral of `failure` is `1−μ_n`. Measurability is standard because the finite cone test is defined by finitely many continuous inequalities on each pair of top-dimensional cubes. The paper's conditioning-on-distinct-topologies observation is a model interpretation, not a comparator target.

These are substantive limits of the formal coverage. The statement that the new probability theorem follows for the source's measure is mathematically proved on paper using these inputs; it is not advertised as an end-to-end kernel-verified result.

## Proof-source checks

`lean/scripts/sync_submission.py --check` verifies byte-for-byte generation of both independent files. Challenge imports only Mathlib and contains the shared definitions plus the 35 stated targets with intentional placeholders. Solution imports only Mathlib and replays every canonical proof; it does not import Challenge or the canonical proved development. The comparator checks the 35 selected statements, with only the standard axioms permitted. Definitions have no holes. `Audit.lean` is prepared to traverse all canonical and Solution declarations after compilation; that traversal has not run.
