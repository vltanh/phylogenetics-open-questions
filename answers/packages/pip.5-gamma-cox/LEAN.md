# Lean scope

`GammaCoxPIP.Core` represents a finite topologically ordered tree, a stationary substitution model, independent gamma priors and the polynomial likelihood recurrence. `GammaCoxPIP.Proof` verifies the gamma density and integral identities, the expected value of the shifted polynomial under its tilted gamma law, the transform coefficient and degree bounds, nonnegativity of all message coefficients and the equality of the block recursion with the sum over weakly increasing endpoints.

The manuscript proves the source-to-column factorization and the recursive product integration on the entire tree, including the positivity and degree bounds needed by the arithmetic analysis. The executable uses exact rational moments and compares the resulting tree messages with explicit assignment of each column to its possible source.
