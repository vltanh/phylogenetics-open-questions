# Manuscript and Lean statement map

| Manuscript | Declaration | Unfinished proof |
| --- | --- | --- |
| Theorem 1, independent integration and pruning | MarginalPruningChallenge.integratedPruning | Pull the finite state sum through the integral, factor the edge integrals under the product probability law, and prove the reverse-order fold implements the finite tree sum. |
| Theorem 1, spectral diagonal | MarginalPruningChallenge.integratedSpectrum | Expand a finite product of sums and integrate each bounded finite sum to obtain one Laplace moment per eigenword. |
| Theorem 2, histogram transforms | MarginalPruningChallenge.histogramCoefficient | Identify the histogram coefficient with the sum over the corresponding words by induction on the class sizes. |
| Corollary 3, rational evaluation | MarginalPruningChallenge.exactExponentialPruning | Transport the rational scalar sums, products and quotients to real coefficients, then equate full-state pruning and summation. |
| Theorem 4, clipped error bound | MarginalPruningChallenge.spectralError | Prove weighted orthonormal tensor diagonalization and the product-error induction with clipping. |

The draft uses root index zero and increasing parent-to-child
indices. The exact integral is against the product measure on the
edge coordinates. The transition functions are given explicitly
with measurable entries and stochasticity, and their CTMC spectral
formula is supplied as a separate hypothesis. The numerical error
statement assumes weighted orthonormality, an inverse basis and
stochastic exact kernels. It bounds the likelihood error using error on
spectral multipliers.

The source statement about histogram transforms is the coefficient
identity used to apply compressed matrices. The compressed running
time and bit-cost demonstrations, the CTMC and exponential
eigendata calculations for the named model instances, the posterior
intervals and the dependent-prior observation are in the TeX only.
The rational statement exposes the rational expression and connects
it with the real pruning target using exponential moment values.

There are five unfinished library proofs and five intentional
Challenge holes. Lean elaboration, kernel checking and Comparator
were deferred. Exact arithmetic comparisons and metadata validation
are separate checks.
