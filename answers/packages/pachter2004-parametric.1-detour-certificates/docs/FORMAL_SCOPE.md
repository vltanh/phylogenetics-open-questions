# Formal scope

The model has a source, a sink and vertices indexed by the consumed prefix and last move type. Edges carry a retained transition or match count, with separate coordinates available for all emissions and transitions. Real costs act on integer counts. An alignment map is strictly realizable if, at every observation, one common cost makes its chosen summary beat every distinct competitor summary.

| Manuscript step | Lean declarations and hypotheses |
| --- | --- |
| Section 1, alignment graph and projection | `alignment_arc_increases_rank` gives a strict topological rank for each pair-HMM arc. `retained_path_count` commutes the projection with path summation. `projection_preserves_conserved_summary` recovers all omitted coordinates when the full summaries have equal consumed-letter and history totals. |
| Theorem 1, splicing | `splice_difference` validates a replacement with the same start and end state and proves the exact change in the full path count. `realizable_excludes_balanced_detours` rules out every bounded positive integer balance of nonzero detour rows for a realizable map. |
| Theorem 1, strict separation | `strict_cost_iff_hull_omits_zero` uses finite-dimensional convex separation on the retained coordinates. `realizable_iff_detour_hull` gives the equivalence for finite detour rows when every distinct-summary competitor difference is a nonempty sum of detour differences. |
| Theorem 2, two-best step | `two_best_survive_translation` proves that taking the two best distinct summaries per predecessor before translation preserves the two best of the union. The summary ordering uses cost and a lexicographic secondary key. |
| Theorem 2, potential test | `coordinate_potentials_imply_margin` lifts each path into a graph for a differing coordinate. Reachable arc inequalities telescope and the terminal witness gives the unit margin. Arc counts are nonnegative and path counts are bounded by the lifting limit. |
| Theorem 3, marked obstruction | `marked_balance_obstructs_cost` rules out weak cost inequalities with strict inequalities on marked rows when a positive zero combination contains a marked row. |

The manuscript establishes the length and history identities for legal paths, the decomposition at common stateful vertices, integer sparsity and multiplicity bounds, the marked feasibility converse and the lexicographic path automaton, shortest-distance potentials and complexity in the explicitly supplied map. The published global Newton-polytope interpretation also has a separate manuscript argument. The executable checks independently test finite DP ranks, detour feasibility and certificates against full-path enumeration.

The [standalone package](../submission/palomar-source.tar.gz) includes the Challenge, Solution and Comparator for the displayed Lean scope. The pinned kernel checks audit the Solution against the standard axioms.
