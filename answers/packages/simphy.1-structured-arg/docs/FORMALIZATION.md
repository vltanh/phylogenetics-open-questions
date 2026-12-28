# Finite ancestry and conditioning in Lean

The package pins Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and the transitive dependencies recorded in the Lake manifest.

| Target | Paper correspondence |
| --- | --- |
| `active_carrier_cap` | Upper bound on active carriers for partitioned, nonempty site material |
| `crossover_preserves_material` | Disjoint partition of each carrier's descendant material under crossover |
| `zero_crossover_coherence` | Coalescence and population moves preserve equal descendant material across sites |
| `capped_conditional_law` | Geometric identity for a first accepted trajectory within an attempt cap |
| `survival_vanishes` | Geometric survival tends to zero with uniformly positive completion probability |
| `zero_migration_daughter_condition` | At most one founder is exactly one when the daughter is represented |

The manuscript proves the continuous-time construction, the almost-sure completion estimate, and the law's equality with the fixed-locus zero-rate SimPhy process. Lean covers the finite structural and geometric arguments. The axiom audit and Comparator replay certify the targets under Lean, NanoDa and verified Con-Ron.
