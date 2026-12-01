# Paper–Lean alignment

The pinned full build, all 33 original target axiom audits and both Lean and NanoDa Comparator kernels pass. A complete audit covers 965 library and independent Solution declarations, with only `propext`, `Quot.sound` and `Classical.choice` as dependencies. There are 33 principal targets and 92 synchronized theorem headers. The finite statements retain their original hypotheses; stochastic and implementation boundaries are listed below.

All 92 original theorem headers are preserved after escaping the reserved identifiers `λ` and `hλ`; `Defs.lean` and the comparator configuration are byte-identical to the archived PR. Proof repairs normalize finite products/sums, retain recursive call boundaries during rewriting, and use the pinned Mathlib matrix-exponential transparency convention. The challenge generator now finds the top-level theorem assignment instead of cutting at a named argument, and removes only the 33 configured target proofs while retaining all 59 supporting proofs. No target or model was weakened.

## Actual definitions

`Defs.lean` defines three natural charge counts, the six genuine JC charge-merger types and their multiplicities, a finite state cube restricted by total count, the actual count generator, the analytic matrix exponential, ordinary count convolution, the four Walsh observation polynomials, the finite ancestral recurrence and the recursive observed tree. None of these definitions assumes an annihilator, a probability value or a likelihood oracle.

`Symbolic.lean` defines `PriorTree`, with positive mutation rates, nonnegative coalescence rates and nonnegative edge waiting masks. It realizes each edge duration as a linear combination of common species waiting times and recursively constructs its finite signed exponential expansion. For an actual ranked species tree the masks are the consecutive zero/one vectors prescribed by its event ranks. The manuscript uses positive coalescence rates; several algebraic lemmas also permit zero.

The formal vector orientation is **row coefficients indexed by source counts**. An edge acts as `v ᵥ* exp(t • Q)`. This matters for the substochastic interpretation: the rows of `Q` sum to minus the mutation killing rate.

## Principal targets

All listed names have the `PatternPruning.` library prefix and `PatternPruningChallenge.` independent-submission prefix. `CostShape.` is an additional nested namespace where shown.

| Paper location | Declaration | Exact role |
| --- | --- | --- |
| §2 state space | `state_card_le` | The actual finite subtype has at most `(n+1)^3` states. The sharper stars-and-bars equality is elementary background, unnecessary for the bound. |
| Equation (2) / six moves | `move_lowers` | Every positive-multiplicity actual move strictly lowers count. |
| Equation (2) | `sum_move_weights` | The six actual multiplicities sum to `choose(k,2)`. |
| Theorem 2 | `lambda_strictMono` | Distinct exit values follow from `c ≥ 0`, `r > 0`. |
| Equation (3) | `generator_diagonal` | Actual diagonal is `−lambda(grade)`. |
| Equation (3) | `sum_generator_row` | Actual row sum is `−r * grade`. |
| Theorem 2 / Equation (5) | `generator_annihilator` | The degree-`n+1` product annihilates the actual generator; no annihilator hypothesis is supplied. |
| Theorem 2 | `spectralPolynomial_natDegree_le` | The explicit interpolation polynomial has degree at most `n`. |
| Theorem 2 / Equation (6) | `actual_generator_spectral` | Polynomial evaluation equals the actual analytic matrix exponential. |
| Theorem 2 / edge application | `actual_edge_spectral` | Applies that identity to an arbitrary signed coefficient row. |
| Equation (4) | `rootMoment_succ_stable` | Capacity-many descent steps suffice for the actual root recurrence. |
| Equation (4) | `rootMoment_recurrence` | The stabilized finite root function obeys the actual first-event equation. |
| §2 ancestral bounds | `rootMoment_bounds` | The actual finite root recurrence remains in `[0,1]`. |
| Theorem 1 | `prune_eq_expansion` | Actual recursive pruning equals the explicit uncompressed inverse-Fourier expansion. |
| Theorem 1 | `site_probability_eq_expansion` | Equality persists after the actual linear root evaluation. |
| Theorem 1 | `expansion_length` | That uncompressed expansion has `4^leafCount` terms. |
| Theorem 1 / support | `evolve_preserves_support` | The actual analytic edge operation preserves count support; proved through the actual spectral polynomial. |
| Theorem 1 / support | `prune_support` | Positive-rate tree pruning is supported within the subtree leaf count. |
| Theorem 1 / capacity | `convolution_has_no_truncation` | With sufficient capacity, every nonzero child-pair term has an actual represented target. |
| Theorem 3 | `CostShape.forkWork_bound` | `20*forkWork + leaves ≤ leaves^6`, by a telescoping sixth-power inequality. |
| Theorem 3 | `CostShape.normalized_work_bound` | The normalized convolution-plus-edge envelope is at most `3*leaves^6`. This is not a measured primitive-operation constant. |
| Theorem 3 / memory | `retained_subtree_capacity` | Cubes of disjoint retained subtree sizes sum to at most `n^3`. |
| Theorem 4 | `waitKernel_integral` | Actual improper exponential integral equals the exact rational Laplace factor. |
| Theorem 4 | `productKernel_integral` | Actual finite product integration factors under the product restricted-Lebesgue measure. |
| Theorem 4 / prior | `priorDensity_integral` | The independent exponential waiting density integrates to one. |
| Theorem 4 | `finite_exponential_prior_integral` | Exact integral of a finite signed exponential expansion, with integrability proved. |
| Theorem 4 / joint sites | `exponentialMonomial_mul` | Multiplying two exponential terms adds their weight vectors. |
| Theorem 4 / construction | `priorExpansion_correct` | The recursively constructed expansion equals pruning on the realized `PriorTree`. |
| Equation (7) | `prior_site_probability_expansion` | The actual one-site root probability has the constructed finite expansion. |
| Equation (8) | `actual_prior_integral` | Exact Laplace formula for the actual one-site tree pruning. |
| Theorem 4 / finite alignments | `exponentialMonomial_finite_product` | Finite term products add all exponent vectors. |
| Theorem 4 / finite alignments | `actual_alignment_expansion` | Product of actual conditional site probabilities equals the finite joint term expansion. |
| Theorem 4 / finite alignments | `actual_alignment_prior_integral` | Exact integral of the product of actual conditional probabilities with common waiting times. |

## Supporting proof chain

`Generator.lean` proves the sparsity/degree facts directly from the six moves. `Filtration.lean` first proves the graded-annihilator argument for a finite matrix and then instantiates it with those proved generator properties. `Spectral.lean` derives Lagrange projector identities and uses Mathlib's actual exponential intertwining theorem. `Bridge.lean` supplies the actual-generator specialization and root fuel argument. `Support.lean` derives polynomial and analytic degree preservation; it does not assume a support oracle. `Pruning.lean` proves distributivity of the defined convolution and linear edge maps. `Cost.lean` proves the precise integer inequalities used by the algorithm analysis. `Laplace.lean` proves integrability and the actual improper/product integrals. `Symbolic.lean` connects those integrals to the actual finite tree recurrence, including dependent finite products for alignments.

## Explicit background and implementation boundaries

1. **Probability-process semantics.** The standard JC character identity, Kingman genealogy, first-event/Feynman–Kac interpretation and sampling consistency are explained in the manuscript and credited as background. Lean starts from the explicit charged generator; it does not construct random genealogies or prove the stochastic sampling-consistency theorem. An independent labeled-partition oracle retains zero-charge lineages and checks the reduction on concrete complete pattern tables.
2. **Finite species-tree bookkeeping.** `PriorTree` can express every ranked binary species tree with its consecutive waiting masks. The conversion of labeled species trees/rankings into this representation, the Yule mass on histories and finite Bayesian normalization are conventional finite bookkeeping, not new formal probability theorems. The executable enumerator verifies the 2–5-taxon history/topology counts.
3. **Algorithmic accounting.** The code performs at most six off-diagonal updates per source state. Sparse Horner needs `m` such actions, so cubic vectors give `O(m^4)` edge work. Child convolution uses at most the product of the child vector sizes, each bounded by a constant times the cube of its positive leaf count. `CostShape` formalizes the sums of these envelopes, while the manuscript explains their implementation connection. Its normalized constant 3 is not the exact constant for Python operations.
4. **Memory and real arithmetic.** The cubic memory guarantee assumes depth-first freeing of consumed messages; optional caches in the sample programs can retain more. The relevant disjoint-subtree cubic inequality is formalized. Scalar exponential evaluation is counted separately, and no rational bit-complexity bound is claimed.
5. **Numerical software.** The Python files, their dictionary layout, rounding implementation and runtime behavior are checked executable artifacts, not extracted verified Lean code. The interval evaluator uses standard substochastic uniformization and rational outward bounds. Its rate/time/precision-dependent cost is distinct from the spectral real-arithmetic theorem.
6. **Full output and posterior size.** A complete `4^n` table, symbolic age integration, all rooted histories, and shared-age alignment expansions can be exponentially large. No formal or manuscript theorem assigns them the conditional `O(n^6)` bound. Product likelihoods assume independent genealogies conditional on the species parameters; linked sites sharing a gene tree are outside that claim.
7. **Novelty and review.** SNAPP, earlier mutation-free pruning, diffusion/moment methods and five-taxon calculations are credited. No exhaustive novelty certification, original-author endorsement or human expert review is claimed.

## Submission synchronization

`lean/scripts/sync.py` concatenates the library modules in dependency order and removes project imports. It preserves all declarations, definitions, structure fields, local instances, namespace scopes and section binders. The independent Solution imports only Mathlib. Challenge is generated from the same text by replacing only the 33 configured target proofs with deliberate holes, retaining the 59 supporting proofs and every definition. The script checks byte-for-byte regeneration, target membership and absence of admissions/custom axioms in the full source.

The metadata, Comparator list and `targets.json` refer to the same 33 principal declarations. The remaining 59 proved theorem headers are supporting lemmas, not hidden assumptions. Source synchronization itself does not rerun Lean. The pinned build, all target audits, complete declaration audit and both Comparator kernels were executed separately and passed.
