# Selection and stopping record

**Question status: Partial — `roychoudhury2015.1`.**

The question dates to 2015 and asks for an explicit analytic obstacle to be removed: a fixed positive lower bound on Gaussian tree covariance determinants. The repository/PR audit reported no prior work on this exact question. It was selected after completion of `dinh2016.1`, because direct empirical Gaussian likelihood geometry looked capable of replacing a general noncompact Wald argument.

## Established

The empirical Gaussian loss has an exact spectral excess decomposition. One feasible-reference comparison gives explicit lower and upper bounds on every whitened precision eigenvalue and a mean-error bound. The bounds shrink to equality as empirical moments approach the truth. Complete deterministic and almost-sure consistency implications are proved in the source draft. Arbitrarily accurate global approximate minima exist without assuming compactness or attainment.

The application includes actual Brownian clade covariance matrices. Their coefficients cannot escape when their covariance trace is bounded; this proves each cone closed. Finite unions remain closed. Root-augmented distances converge, and wrong closed topology cones are eventually excluded under explicit geometric identification. This is stronger than assuming an abstract compact parameter space or assuming that the estimator remains bounded.

## Prior-work boundary

Zwiernik–Uhler–Richards already analyze determinant-unrestricted linear Gaussian covariance models and known Brownian tree structures. Their full primary preprint was inspected and credited. The standard Gaussian ingredients and general consistency principle are not claimed as new. The deliverable is a concrete quantitative bridge, source-reviewed formalization, and a precise partial resolution of the catalogue request.

## Remaining and reason to stop

The original article's complete model, the meaning of `κ`, and its exact tree metric are unavailable from accessible primary text. The generic Gaussian theorem may subsume that model, but this has not been established. The parameter/metric identification and exact likelihood attainment, if required, remain to be matched. Optimizer computation and convergence rates are outside the result.

The source search was capped once the accessible primary evidence was exhausted. The useful theorem and its limitations are preserved for review; further work should start by obtaining the original complete article instead of extending an unverified model interpretation. The package remains Partial and should not be described as a solved catalogue row.
