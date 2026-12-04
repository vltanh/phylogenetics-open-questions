# Formalization status

| Paper | Declaration | Proof work |
| --- | --- | --- |
| Theorem 1 | `tkf_boundary_rows` | Establish nonnegative rows from the TKF92 scalar expressions. |
| Theorem 1 | `stationary_lift` | Sum boundary flow and length-biased occupation. |
| Theorem 2 | `compressed_likelihood` | Factor the dense one-step sum and induct on consumed length. |
| Theorem 2 | `compressed_boundary_count` | Factor the two sums to obtain the kind-level count. |
| Section 2 | `gem_monotone` | Apply Jensen to the posterior path weights. |
| Theorem 3 | `beta_quadrature` | Construct the quadrature for the length-biased beta law. |
| Theorem 3 | `quadrature_reweighting` | Verify the new normalization and occupation weights. |
| Theorem 3 | `matched_window` | Expand the degree-zero, degree-one and degree-two run factors, then multiply along each path. |

The draft defines the original boundary matrix, finite subtype transitions, stationary distribution, lattice recurrence and quadrature moments. The complexity, continuous tail and aggregation across all boundary paths are explained in the manuscript. The eight theorem bodies are unfinished. Challenge and Solution share the definitions and list matching targets. Lean elaboration and Comparator execution are deferred.
