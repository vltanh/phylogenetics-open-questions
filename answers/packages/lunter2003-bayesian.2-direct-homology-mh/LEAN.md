# Lean and Palomar

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with the transitive dependencies in the lockfile. Lean and Comparator compilation are deferred. All eight Solution proofs remain explicit placeholders.

| Draft declaration | Manuscript statement |
| --- | --- |
| `merge_preserves_feasibility` | §2, merging incomparable blocks preserves the leaf order and acyclicity |
| `split_preserves_feasibility` | §2, splitting a block yields a feasible homology with incomparable children |
| `connected_homologies` | Theorem 1, valid moves connect the entire feasible partition space |
| `split_merge_mass` | Theorem 1, count anchor and tree-edge choices to obtain the Hastings factor |
| `mh_flux_symmetric` | Theorem 1, the accepted proposal flux is symmetric |
| `prefix_count_matches_displays` | Theorem 2, the one-block prefix count agrees with explicit display enumeration |
| `projected_flux_symmetric` | Theorem 2, summing reversible flux by display fibers preserves detailed balance |
| `projected_objective_eq` | Theorem 3, the finite quadratic objective coincides with the display objective on lifted functions |

The definitions index residues by leaf and position, and distinguish partitions, display orders and structural likelihood weights. The exact TKF91 support construction, backward unranking and finite spectral/variance comparisons remain at paper level. The finite Lean target for variance states the quadratic objective identity used by the paper's variational proof. The archive includes the manuscript, reference checks, draft declarations, and pinned dependencies.
