# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves the projector and path inequalities, affine crossing and genericity results, tree moves, clade and triple bounds, exact ordinary distance and excess for reversed combs, and block inequalities. For the general test it proves the basis shear, coordinate subspace identities, rank test, threshold inclusions and reversed block formulas. Construction and gluing of the tree space, existence and tracking of adapted bases, the itinerary equivalence, hierarchy counting and operation bounds use the manuscript arguments. Binary endpoints may have simultaneous events. The itinerary records changes between consecutive binary intervals, with no extra trees inserted at an instant. Recognition uses polynomially many operations. Comparing the count to the shortest ordinary path can require exponential search in this algorithm. A rejection gives no general time-tree distance formula.

## Argument

The triple depth changes by at most one per move. Splitting just before the initial depth could reach zero forces the entire opposing depth to be built in the remaining moves. The recursive path attains this bound. The affine witnesses separate inversion times by binary powers. In a simultaneous basis, an intersection of prefix spans selects the common coordinates. A shear preserves every prefix containing the earlier coordinate whenever it contains the later one.

## Paper and Lean

The [declaration map](checks/statement-map.json) gives the canonical module and the corresponding Challenge declaration. Each source label locates the mathematical argument that uses the declaration.

| Paper | Formal interface |
|---|---|
| Lemma 1 and Theorem 2 | Projector orthogonality, Frobenius distances and calibration of chamber paths. |
| Theorems 3 and 7 | Affine inversions, generic simple crossings and binary powers separating the witness times. |
| Lemma 4 | `Moves` charges a rooted interchange one unit and a child swap zero. `triplet_bound` needs at most one occurrence of the anchor. `reversal_exact` takes `k = n - 3` and proves distance `2*k+1`. |
| Theorem 5 | `reversal_excess` expresses the difference from the inversion count as `k.choose 2`. |
| Theorem 6 | Common cuts in permutations, numerical block inequalities and active paths separated by an edge boundary. |
| Theorem 8 | `prefix_shear` preserves earlier spans. `relative_rank_test` tests membership modulo a prefix. `threshold_sandwich` bounds the interpolated span. `simultaneous_prefix` and `prefix_pair` give the subspace and membership calculation in (13). |

The tests in `checks/verify.py` include incompatible quartet prefixes, simultaneous changes, rank swaps and exact shortest-path searches. They generate [results](checks/results.json) from rational input.
