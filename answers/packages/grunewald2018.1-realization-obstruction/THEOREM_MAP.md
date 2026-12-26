# Paper / Lean / submission correspondence

The pinned Lean build passed. All twelve Solution targets passed the standard-axiom audit. The two graph certificates were additionally checked by an independent agent using the literal Lean arrays.

| Paper statement | Lean declaration(s) | Exact scope |
|---|---|---|
| Proposition 1, corrected decomposition count | `decomposition_count` | Exact finite-sum identity from standard 2-tree edge/triangle counts; those standard graph counts are cited/background |
| Binary interior count | `shape_count` | Structural induction on actual full binary shapes |
| Explicit deletion-path certificates | `certificate_twoConnected`, `graph8_twoConnected`, `graph21_twoConnected` | Actual paths avoiding the deleted vertex |
| Theorem 2, eight-vertex obstruction | `eight_vertex_obstruction`, `no_cover_by_cardinality` | Literal graph hypotheses and impossibility of every triangle-to-interior surjection |
| Uniform necklace remark | `necklace_count_gap` | Uniform arithmetic inequality; general modular-cycle graph construction is a hand proof |
| Theorem 3, 21-vertex graph and Hall violation | `repaired_count_obstruction` | Literal graph hypotheses, 19 triangles and explicit 15-on-15 Hall witness |
| Theorem 3, restricted-tree capacity | `no_local_injection`, `repaired_local_capacity` | Exact injection impossibility for every binary shape with 15 unrooted leaves |
| Theorem 3, tree interpretation | `repaired_no_realization` | Conditional on the explicitly named, published median-to-Hall implication |
| Proposition 4, exact sparse realization criterion | No unconditional existence target | Credited Dress–Steel corollary, already stated in earlier repository work |
| Theorem 5, pair-deleted inequalities | `hall_iff_pair_deleted` | Exact equivalence of surplus Hall inequalities and all pair-deleted Hall inequalities |
| Theorem 5, matchings / Python | `repaired_matching_obstruction` for inequality form | Ordinary matching Hall theorem and Python refinement are external to the Lean core |

The 12 Palomar target headers are generated verbatim from the library. Challenge copies only canonical definitions and literal input data and imports only Mathlib. Solution imports the proof library. `sync_challenge_defs.py --check` checks exact source identity; this is a synchronization check, not a substitute for Comparator.
