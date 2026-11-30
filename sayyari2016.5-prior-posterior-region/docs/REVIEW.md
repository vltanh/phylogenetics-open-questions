# Verification and proof boundary

## Completed

- Hand derivation of the exact MSC likelihood factorization and inverse-Bayes construction.
- Convex lower/upper bounds for arbitrary probability measures, with explicit integrability assumptions.
- Complete intermediate-value proof of two-atom realization, including both interval endpoints.
- Unrestricted construction and a strengthened construction with both branch lengths strictly positive.
- Explicit inverse MSC branch coordinate, nonnegativity, strict positivity, and bounded-interval transfer.
- Strict expectation inequality for positive branches, complete tied-count point realizations, and the exact single-point prior criterion.
- Independent exact arithmetic: 560 original priors and 896 inverse priors.
- Independent actual-likelihood replay for 120 fractional-count three-atom inputs reconstructed using two atoms.
- Source inspection against Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including `ConvexOn.map_integral_le`, `Convex.integral_mem`, `convexOn_rpow`, `intermediate_value_Icc`, `integral_withDensity_eq_integral_smul`, `integrable_withDensity_iff_integrable_smul`, and `integral_eq_zero_iff_of_nonneg_ae`.
- Literal standalone definition, proof and target-header synchronization, with 50 distinct targets.
- No admissions, custom axioms, unsafe declarations or implementation overrides in library/Solution sources.
- The audit command rejects any dependency outside `propext`, `Classical.choice`, and `Quot.sound`; it checks all declarations in project modules as well as every selected target. Its runtime execution remains pending.
- Official `formalization.yaml` v0.4 schema validation.
- Six rendered PDF pages visually reviewed; no clipping or overfull boxes.

These checks support a source-reviewed **draft**. They do not replace Lean elaboration and kernel checking.

## Explicit boundary

The original MSC quartet probability formula is the model definition. The continuous-time coalescent derivation is published background. Formal measure statements retain the natural measurability, positivity and integrability hypotheses; the paper explains why bounded local likelihoods satisfy them. Integral necessity and the explicit two-atom inverse construction jointly give the stated posterior-image theorem. No hypothesis asserts the desired region, a moment representation, or the existence of a two-atom prior.

The scalar inverse calculator is ordinary Python using finite precision. Its output includes a Bayes replay error; no numerical certification or Lean extraction is claimed. The formal proof covers existence, algebra and continuous moment geometry.

## Not run

Lean compilation; kernel replay; runtime axiom-dependency audit; Comparator; NanoDa; external Palomar submission; human peer review.

## Coordination review

The coordinating agent independently reviewed the mathematical argument and the paper/source correspondence. The review requested explicit proofs of the inverse branch coordinate, strict expectation positivity, tied-count attainability, and the single-point prior criterion. The new `Coordinates.lean` module supplies these bridges. The reviewer found the main moment-region argument mathematically sound. This is an agent source review, without compilation or independent human peer review.
