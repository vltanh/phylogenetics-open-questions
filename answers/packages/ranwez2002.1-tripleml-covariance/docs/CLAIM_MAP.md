# Paper and Lean statements

| Manuscript result | Draft declaration in `TripleCovChallenge` | Scope |
| --- | --- | --- |
| Theorem 1, local fit | `local_fit_derivative` | The finite score mean has a local implicit root branch and its Fréchet derivative is the inverse signed score Jacobian applied to the frequency-weighted score. The Lean statement uses the ambient frequency space, which includes the simplex tangents. Diagonal block invertibility implies the whole inverse in the paper. The Lean declaration takes the whole inverse explicitly. |
| Theorem 1, forward substitution | `forward_response`, `forward_solution` | The equation for each coordinate block is equivalent to the recursive response using its inverse. The recursion has a unique solution for the finite ordered blocks, including blocks of different dimensions. |
| Theorem 1, distance response | `distance_derivative`, `covariance_projection` | The chain rule projects the site response to distances. The finite weighted centered covariance transforms by congruence, so a contrast can be evaluated without forming the full distance covariance. |
| Proposition 2, Add | `add_basis_invariance` | The quadratic is invariant under an invertible row-basis transformation. The statement expresses the changed inverse by congruence. |
| Proposition 3, Pos | `positivity_optimal` | The explicit inverse-covariance weights sum to one, achieve the stated minimum variance, and uniquely minimize over real unit-sum weights. |

All seven declarations have unfinished library proof bodies. The finite multinomial central limit theorem, delta method, plug-in consistency, locally stable-history transfer, and chi-square limit for a prespecified pair are argued in the manuscript. The Lean draft covers the deterministic identities and local derivative underlying those statistical arguments. The likelihood models and solver, choice of data-dependent triplets, numerical checks and reconstruction performance are outside the Lean statements.
