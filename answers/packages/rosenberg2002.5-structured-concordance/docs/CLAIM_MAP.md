# Paper and Lean statements

| Manuscript result | Declaration in `StructuredConcordance` | Scope |
| --- | --- | --- |
| Theorem 1, rate multiplicities | `migration_rate`, `within_type_rate`, `between_type_rate` | Counts the individual lineage or labeled-pair terms that lead to each reduced move with a given deme rate. Rates may be any real number for these algebraic identities. |
| Theorem 1, epoch boundaries | `boundary_invariant` | The independent destination assignment kernel retains the same distribution of target counts from labeled states with equal source counts. The algebraic statement uses products of entries without requiring the kernel to be row stochastic. |
| Theorem 1, generator lumping | `forward_lumping` | The projected forward generator agrees with the reduced forward generator when the rates into every reduced state match for each representative. |
| Theorem 1, rejected coalescence | `monophyly_obstruction` | A clade containing part of a species and part of another species is incompatible with monophyly of that species. |
| Proposition 2, state bounds | `occupancy_count` | Stars-and-bars count for all type occupancies with a bounded total. The paper multiplies these counts and adds its absorbing states. |

The labeled rates into a count block are the hypothesis of `forward_lumping`. The manuscript uses the rate identities and the target-specific transition rules to establish that hypothesis. The complete path criterion, the stochastic epoch and absorption formulas, the uniformization error bound, and the assembled state bounds appear in the manuscript.
