# Paper–Lean correspondence

**Status: Partial; source-reviewed and uncompiled.** There are **47 synchronized Challenge/Solution targets** and **two copied pure-definition blocks**, including the concrete placement construction. A complete proof-script draft is supplied for each listed formal target. This document distinguishes the exact mechanized statements from conventional graph interpretation and runtime analysis. No theorem is assumed under a definition that simply restates the claimed optimization conclusion.

| Paper content | Lean declaration(s) | Exact scope |
| --- | --- | --- |
| Signed-cost normalization | `minimum_le`, `normalized_nonnegative`, `normalization_identity` | Finite rational rows; exact baseline/residual identity. |
| Theorem 1: constructive simultaneous insertion | `prune_graft`, `prune_decorate`, `simultaneous_restriction`, `one_outside_restriction`, `placement_restriction`, `placement_unique` | Actual rooted binary syntax, edge ladders, deletion and unary suppression; canonical filtered buckets supply the independent placements, with single-leaf uniqueness. The routine anchored-syntax/unrooted-graph identification is explained on paper. |
| Restriction composition | `prune_composes` | Literal repeated pruning equals intersection of keep predicates. |
| Insertion-edge count | `node_paths_count` | A rooted syntax with r−1 leaves has 2r−3 nodes/edge positions. |
| Literal four-core table | `literal_quintet_table`, `literal_center_preserved` | Finite evaluation of all 15 inserted trees and their actual edge-cluster splits; table entries are not assumed. |
| Theorem 2: exact four-core finite value | `conditional_lower`, `conditional_attained`, `four_core_lower`, `four_core_attained` | Explicit local profiles are exactly the five allowed insertion choices per outside taxon. Exact arithmetic value and attaining choices are proved. `placement_objective` supplies equality with an actual decorated-tree restriction objective and `placement_unique` supplies valid distinct labels; relabelling from arbitrary taxon names and conventional graph quartet semantics are not packaged as one universal cost-bridge theorem. |
| Theorem 2: arbitrary core size | `independent_insertions_exact`, `placement_restriction`, `placement_unique`, `placement_objective` | Exact finite min-sum optimization and an actual tree-realization construction, including equality of every additive one-outside-restriction objective. `placement_unique` proves coverage and uniqueness of the actual leaves, with locations in `nodePaths`. Enumerating all core graphs and identifying an arbitrary tree's deletion edge use the elementary representation argument in the paper. No abstract compatibility oracle is assumed. |
| Corollary 3: safe budget exclusion | `exclusion_sound` | Nonnegative omitted costs, explicit center state, arbitrary rational budget and baseline. All ties are retained. |
| Finite hard-constraint encoding | `finite_penalty_excludes` | A nonnegative cost term greater than the budget forces total cost above the budget. |
| Theorem 4: hierarchy | `selected_mono`, `core_hierarchy`, `full_core_exact` | Actual finite support selection `(Q \ C).card ≤ 1`, nonnegative costs, and exact finite minima. |
| Theorem 4: affected centers | `replacement_injective`, `replacement_not_center`, `update_neighborhood_count`, `selected_sum_update_locality` | Concrete replacement cores are distinct; absent selected supports cannot affect the selected objective; the finite index set has 4(n−4)+1 entries. Identifying all affected quintet-message references and RAM/heap operation accounting remain the explicit paper/algorithm proof. |
| Theorem 5: arbitrary-size weighted family | `example_arm_table`, `example_arm_minimum`, `example_conditional`, `example_exact` | Exact rational local costs and finite sums over an arbitrary outside index type. Literal tree realization connects the attained local choices to the global support class. |
| Six-taxon improvement over the historical conflict-count bound | `checks/verification-results.json` and independent exhaustive checker | Computational certificate across all 105 unrooted trees; supplementary evidence, not a selected Lean theorem or an asymptotic claim. |

## What is deliberately outside the formal targets

- The standard correspondence between an unrooted binary graph with one anchor leaf and rooted binary syntax, including graph-isomorphism quotients and arbitrary relabellings.
- One all-in-one theorem universally identifying the sum over graph-induced quartet topologies with the concrete core profile arithmetic. The construction, pruning identities, finite table, and arithmetic are formalized separately; their assembly is reviewed in the paper.
- RAM and bit-cost accounting, priority-queue implementation, and formal refinement of Python code.
- Empirical search-time improvement, biological estimation accuracy, and novelty certification.

The paper's proof does not depend on any missing mathematical existence lemma: the simultaneous graph construction and its restriction verification are fully given. The limitations above concern the exact breadth of the uncompiled formal interfaces. Lean compilation and review may expose elaboration or library-API issues; this draft does not imply kernel acceptance.
