# Paper and Lean statements

| Manuscript result | Draft declaration in `GrowthMigrationChallenge` | Scope |
| --- | --- | --- |
| Section 2, group clock | `integrate_hazard`, `inverse_clock`, `clock_exhausted` | Integrated local exponential intensity, its explicit inverse for reachable thresholds, and the finite-hazard condition for a decreasing intensity. |
| Theorem 1 | `gamma_scale_posterior` | The product of a Gamma kernel and event-exposure factors from all loci is the updated Gamma kernel, with summed counts and exposures. It is an identity of unnormalized real densities. |
| Section 3, prior refresh | `refresh_balance` | Pointwise detailed balance for the accepted part of an independence proposal from the prior when both likelihoods are positive. |
| Proposition 2 | `refresh_acceptance_bound`, `geometric_error` | The same pointwise acceptance lower bound and the deterministic geometric recursion implied by the residual transition. |

The manuscript supplies the history construction, normalization and survival law, the identification of likelihood and genealogy factors, and the kernel argument from minorization to total variation. Those parts are outside the Lean statements. Six library bodies are unfinished, and the short acceptance-bound proof is uncompiled. The seven Challenge placeholders correspond to the seven statements. Lean, Comparator and NanoDa were deferred.
