# Paper and Lean statements

| Manuscript result | Draft declaration in `StructuredConcordanceChallenge` | Scope |
| --- | --- | --- |
| Theorem 1, rate multiplicities | `migration_rate`, `within_type_rate`, `between_type_rate` | Counts the individual lineage or labeled-pair terms that lead to each reduced move with a given deme rate. Rates may be any real number for these algebraic identities. |
| Theorem 1, epoch boundaries | `boundary_invariant` | The independent destination assignment kernel retains the same distribution of target counts from labeled states with equal source counts. The algebraic statement uses products of entries without requiring the kernel to be row stochastic. |
| Theorem 1, generator lumping | `forward_lumping` | The projected forward generator agrees with the reduced forward generator when the rates into every reduced state match for each representative. |
| Theorem 1, rejected coalescence | `monophyly_obstruction` | A clade containing part of a species and part of another species is incompatible with monophyly of that species. |
| Proposition 2, state bounds | `occupancy_count` | Stars-and-bars count for all type occupancies with a bounded total. The paper multiplies these counts and adds its absorbing states. |

The paper gives the pathwise criterion for successful accepted merges, the derivation of the epoch exponential and infinite-epoch linear systems, and the uniformization error argument. The draft Lean declarations cover the deterministic components listed above. Six library proofs are unfinished and the migration-rate proof is uncompiled. Challenge has seven placeholders. Lean compilation, Comparator, and NanoDa were deferred.
