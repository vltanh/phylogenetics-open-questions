# Lean draft

The package pins Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and the transitive dependencies recorded in the Lake manifest.

| Target | Paper correspondence |
| --- | --- |
| `active_carrier_cap` | Number of carriers in a finite-site ancestry |
| `crossover_preserves_material` | Crossover partitions the descendant material at every site |
| `zero_crossover_coherence` | Sitewise genealogies share their ancestral merges in the zero-rate regime |
| `capped_conditional_law` | Probability of an accepted trajectory by a finite attempt cap |
| `survival_vanishes` | Geometric bound from a uniformly positive completion probability |
| `zero_migration_daughter_condition` | At-most-one founder reduces to exactly one for a represented daughter |

The draft uses the descendant sets at each site to express the carrier-partition invariant underlying the paper. The lack of explosion and the construction of the full continuous-time path law from event rates and dated schedules are proved in the manuscript. The Lean draft states the finite structural results and the probability identities used there. The six theorem bodies contain explicit gaps. Definitions contain no placeholders or added axioms. Lean and Comparator execution were deferred.
