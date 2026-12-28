# Draft Lean scope

The Lean structures retain separate insertion and deletion masses, branch
survival and insertion probabilities, the common ancestral count
prior with positive probability of at least one block, and explicit path summation over the observed word pair.

| Manuscript | Lean target |
| --- | --- |
| Proposition 1, stationary reversible obstruction | `pulley` |
| Equations (1)–(3), generating function of observed lengths | `length_pgf` |
| Theorem 2, cross-ratio cancellation | `cancel_insertion` |
| Theorem 2, identification with unequal branches | `unequal_branch_identifiability` |
| Proposition 3, identification with separated supports | `support_separated_identifiability` |
| Corollary 4, clock fraction and rate ratio | `recover_fraction` |
| Corollary 4, minimal-length letter mixture before division | `minimal_pair_mixture` |
| Theorem 5, exact phased forward equations | `phased_forward` |

The spectrum argument for time calibration, equal-branch detection,
branch-specific clock obstruction, runtime, event-count derivatives and
estimation consistency remain in the manuscript. Each draft target has an
explicit `sorry`. Lean elaboration and Comparator evaluation were deferred.
