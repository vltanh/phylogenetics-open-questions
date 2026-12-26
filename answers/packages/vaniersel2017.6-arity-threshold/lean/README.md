# ArityThreshold

[Manuscript](../docs/paper.pdf) · [Challenge](palomar/ArityThreshold/Challenge.lean) · [Solution](palomar/ArityThreshold/Solution.lean)

Lean proves vertex visibility, the weighted and complete bounds, finite source equality and invariant tests for numbered graphs with labelled observations. The effective enumeration and nesting argument are in the manuscript. Lean proves the block and marked reticulation bounds, code histogram, connectivity test and arithmetic estimate. The optimum and pair reductions assume the forcing and construction data established in the paper. The graph classification, unconditional obstruction and graph counts in GraphGoals are proposition definitions.

The Challenge states the targets independently of the proofs. The axiom audit covers the library and Solution. [Results](ArityThreshold/Results.lean) records the unconditional graph questions. The [code calculation](ArityThreshold/Codes.lean) uses indices 0 through 2 for ordinary insertions on slots, 3 through 8 for triangles, and 9 through 11 for path requests or insertions on gall arcs.

| Declaration in `ArityThresholdChallenge` | Manuscript |
|---|---|
| `vertex_visible` | Theorem 3, survival at every stage of unary suppression |
| `deck_bound` | Theorem 4, uniform incidence bound |
| `fibre_exact` | Theorem 4, exact finite set of numbered sources |
| `property_range` | Theorem 4, range of a natural-valued invariant |
| `vertex_cap` | Theorem 4, binary vertex bound |
| `block_bound` | Theorem 7, lower bound from marked reticulations and contacts |
| `assembly_optimum` | Theorem 7, optimum from core bound, forcing and assignment |
| `no_transfer` | Theorem 7, obstruction from touching marked blocks |
| `local_test` | Theorem 7, level-one criterion in the request graph |
| `all_linked` | Theorem 10, width for connected requests |
| `extension_counts` | Corollary 8, distribution on codes |
| `exceptional_codes` | Corollary 8, exceptional code pairs |
| `core_maximum` | Theorem 10, upper bound from slot counts |
| `transfer_from_data` | Corollary 8, pair criterion given PairData |
| `obstruction_from_data` | Corollary 9, obstruction given conflicting PairData |
| `cover_bound` | Theorem 4, weighted pair coverage |
| `determines_iff` | Theorem 4, singleton criterion |
| `information_gain` | Theorem 4, comparison of realized decks |
| `marked_bound` | Theorem 7, lower bound with distinct reticulations outside the core |
| `restriction_joins` | Lemma 1, monotonicity of the reticulation count |
