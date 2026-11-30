# Formalization boundary and correspondence

**Status:** AI source-reviewed proof draft; not compiled, elaborated, kernel checked, axiom audited, or accepted by Comparator/NanoDa. Challenge has deliberate placeholders; library and standalone Solution contain complete drafted proof bodies.

## Actual Lean definitions and theorems

The Lean code defines the signed coordinate of the metric projection of a point onto a two-ray line, its squared residual, its pointwise energy, **actual finite-sample ray moments**, aggregate energy, and the reduced log-likelihood polynomial. It also defines the real exponential model partition factors, mixture probability, moment map, variance and Fisher-information formula.

The proved interfaces are grouped as follows:

- `Algebra`: signed-coordinate difference/square, Pythagorean residual identity, quadratic energy expansion, literal finite-sample score sums, **exact log-likelihood energy cancellation** and orientation invariance. These refer to the actual defined sample statistics, not arbitrary promised score values.
- `Potential`: exact exponential factorization, interior mixture weight, Fisher-information/variance algebra and positivity. The root uniqueness and radius lemmas explicitly assume the monotonicity/weight lower-bound conclusions established by calculus in the manuscript.
- `Product`: exact independent-factor gain decomposition, one-element exchange, additivity, decision margin and optional-rank nonnegative gains.
- `Witness`: exact rational second-moment values, strict origin-pair ranking, and distinct noise-rate fixture.

Independent Challenge/Solution files are generated from the source modules with **literal matching definitions and theorem signatures**. The Challenge contains only target statements and placeholders, the Solution contains complete source proof bodies. The Palomar comparator config lists the same target names and standard permitted axioms.

## Paper results not mechanized in Lean

The following have substantive paper proofs but are not proved as theorems about the actual spider quotient measure in this draft:

- Existence and uniqueness of CAT(0) geodesics on the quotient spider and the metric-projection interpretation of the coordinate formulas.
- Gaussian and half-Gaussian integral evaluation establishing the measure-theoretic normalizer and the exact latent mixture sampler.
- Differentiation of `logTiltedPartition` and strictly positive curvature/strict monotonicity of `momentMap`. Lean proves the **algebraic curvature formula is positive** and uniqueness conditional on strict monotonicity, but not the calculus bridge itself.
- Finite-pair M-estimator strong consistency under a true sample law and identifiability in terms of distinct measures, including the KL and uniform LLN argument.
- Central limit theorem and inverse-map delta method for the fitted free location, and its explicit sampling-model instantiation.
- Full arbitrary-cardinality top-gain selection, whose paper proof is an exchange argument; Lean proves the gain identities and elementary exchange/decision implications.
- Executable refinement from the Python bisection program to the continuous optimizer.

These are explicit dependencies, not custom axioms in the submitted Lean. Therefore the Lean draft **does not directly formalize the entire probabilistic or general product-space theorem**. The text of each Lean theorem matches the corresponding **algebraic/conditional** statement in the paper; do not advertise the complete paper as kernel formalized.
