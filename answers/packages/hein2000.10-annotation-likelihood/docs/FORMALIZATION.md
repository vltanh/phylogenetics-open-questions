# Lean scope

`reversible_branches` contracts two stationary ancestral branches using detailed balance and the semigroup law. `unchanged_marginals` gives the two stationary annotation marginals. The finite mixture results identify the normalized sequence posterior, its Bayes factor correction, the cancellation for missing reports, the spectral formula from the pointwise decomposition and its bound. The report results prove predictive normalization and nonnegative expected log evidence for the induced joint distribution. The calibration theorem uses absolute continuity on the finite observation set.

The integral results extend the normalization, mixture factorization, missingness and spectral identities to a general prior measure with integrable likelihood functions. The generator's weighted spectral decomposition is an explicit input to the spectral identities. The manuscript derives it from a finite reversible rate matrix.

From `lean`, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](../lean/palomar/AnnotationLikelihood/comparator.json) specifies the Challenge and Solution.
