# Lean and Palomar

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile pins transitive dependencies. Lean and Comparator compilation are deferred. The Challenge leaves all eight proofs open. Seven Solution proofs remain explicit placeholders, and the final arithmetic statement has a draft proof.

| Declaration | Manuscript statement |
| --- | --- |
| `affine_scan_is_local_optimum` | §2, the clipped affine row scan gives the full local optimum |
| `multinomial_is_orbit_size` | §3, the multinomial formula counts distinct words of the remaining composition |
| `first_hit_count` | Theorem 1, first-hit completion counting gives the exact tail |
| `surviving_state_card` | Theorem 1, two arrays and a bounded count vector give the stated finite cardinality |
| `composition_ceiling` | Theorem 2, the reverse-graph and letter composition bounds apply to every continuation |
| `forbidden_adjacency_count` | Theorem 3, the tail and Hamiltonian-order counts sum to the factorial |
| `shuffle_upper_rank` | §5, the exact upper rank with ties is superuniform |
| `adjusted_positive_iff` | §5, the score offset gives positive output exactly at or above the cutoff |

The Lean counter defines the recurrence for the multiplicity of each state's completions. Grouping state visits is an implementation choice justified in the paper. The frontier partition interval, running time, complexity class consequence of the Hamiltonian-order count, finite Monte Carlo rank and scope arguments remain at paper level. The standalone archive includes the same definitions, statements, pins, manuscript and reference checks.
