# Logarithmic integral at the positive rate endpoint

The [Lean theorem](lean/EndpointTesting/Kernel.lean) bounds the difference between the integral of the square-root kernel in equation (2) of the [manuscript](../../answers/packages/hill2025.1-endpoint-testing/docs/paper.pdf) and one quarter of the logarithm of the ratio of the integration cutoff to the positive gap. The absolute remainder is at most one whenever the gap is no greater than the cutoff.

The proof splits at the gap, bounds the short interval by its length times the reciprocal gap, and integrates reciprocal upper and lower bounds on the remaining interval. This supplies the logarithmic integral estimate used after the density difference has been rationalized. The density and statistical testing bounds are proved in the manuscript.

Run `lake build` and `lake env lean scripts/Audit.lean` from the [Lean project](lean/). The [comparison configuration](lean/palomar/EndpointTesting/comparator.json) targets the uniform integral bound.
