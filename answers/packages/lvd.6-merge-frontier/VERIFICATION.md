# Verification

Run `python checks/verify.py` from the package root. The exact verifier independently enumerates every nonempty edge subset and tests its connectivity and native LvD boundary count. It examines each bipartition of the subset to enumerate all legal joins, obtains the frontier from those literal joins, and validates the reconstructed schedules.

The comparison exhausts rooted binary shapes with two through eight tips. The checker also computes the caterpillar frontier at eight, 16 and 32 tips. [Recorded results](checks/results.json)

Build and audit the Lean project from the package root.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

| Manuscript step | Lean declarations |
| --- | --- |
| §1, root and exterior-edge boundary conditions | `MergeFrontier.boundary_at_root`, `MergeFrontier.boundary_from_adjacent_exterior` |
| Lemma 1, equality of regions satisfying the same signature | `MergeFrontier.signature_recovers_vertex_region` |
| Theorem 3, exact abstract recurrence on supplied legal joins | `MergeFrontier.target_under_height_iff`, `MergeFrontier.optimum_monotone_in_height` |
| Theorem 4, path-free side of the cherry join and the final count | `MergeFrontier.cherry_join_has_path_free_side`, `MergeFrontier.projected_path_bound` |
| Theorem 5, binary height, rightmost leaf and schedule cost | `MergeFrontier.binary_height_capacity`, `MergeFrontier.rightmost_at_full_depth`, `MergeFrontier.caterpillar_budget_capacity`, `MergeFrontier.caterpillar_attaining_count` |

The [axiom audit](lean/scripts/Audit.lean) uses only `propext`, `Classical.choice` and `Quot.sound`. Lean, NanoDa and verified Con-Ron accept the [Comparator](lean/palomar/MergeFrontier/comparator.json) exports. The manuscript supplies the graph arguments establishing the component and join enumeration, the projection onto a longest path, and the realization of abstract bracketings on a caterpillar.
