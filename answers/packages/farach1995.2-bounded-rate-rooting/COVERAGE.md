# Paper / Lean correspondence

The library uses actual recursive weighted trees and existential simultaneous dates. `fork` identifies roots, so it adds no physical edge or date; each physical edge is represented by a `stem`. An initial `EdgeView` represents a nontrivial unrooted tree cut at one positive edge. All subsequent cuts enumerate its actual stems. This is a representation of the input, not an assumed optimal-root oracle.

| Paper statement | Lean target(s) | Proof route |
|---|---|---|
| Lemma 1, interval extension | `interval_sum` | Construct `max(a,h−d)` and verify the four bounds. |
| Theorem 2, all feasible dates | `feasible_age_iff`, `feasible_iff_clock` | Induction on actual leaves, stems and forks; intersect and extend age intervals. |
| Section 2, component summaries | `summary_clock_iff` | Same induction; a positive common stem cannot increase a rate ratio above an already feasible bound. |
| Section 2, root-only check fails | `root_only_insufficient`, `descendant_rate_obstruction` | Cherry lengths `1,q` below common stem `q²`, for every `q>2`. |
| Theorem 3, optimal edge position | `balance_optimal`, `balanced_positive` | Move toward the balance of nearest-leaf distances, with two clipped boundary cases. |
| Corollary 4, edge optimum and attainment | `edge_optimum_iff`, `edge_attains` | Combine actual component dates, the root inequality and positive optimal nearest distance. |
| Theorem 5, all feasible roots | `root_interval`, `exact_clock_position` | Four linear inequalities; separate `R>1` and `R=1`. |
| Theorem 6, complete traversal | `fast_scan_all_correct`, `all_cuts_count` | Cache induction, outside-component scan, and accumulator equivalence. |
| Theorem 6, global optimum | `global_optimum_iff`, `global_attains`, `global_computation` | Every enumerated cut remains valid; finite minimum is attained and equals the cached computation. |

There are 16 independent Palomar targets, each copied verbatim from the proof-library signature. The standalone Challenge copies `Defs.lean` exactly and imports only Mathlib. The synchronization check compares the complete copied definitions, all signatures and wrappers, then scans library and Solution for proof holes/custom axioms. This is a source check, not kernel validation.

Auxiliary lemmas establish depth bounds, stem invariance, summary values, edge feasibility, actual-cut positivity, and finite-minimum properties. No key phylogenetic result is assumed as a theorem-shaped hypothesis. The only mathematical inputs are the explicitly stated tree positivity and rate bounds.

## Deliberate limits

- The formal tree representation identifies roots of components; a general graph-to-expression parser is not formalized. The Python parser implements the ordinary representation for positive weighted trees, including multifurcations and degree-two vertices.
- Rational closure follows from the explicit additions, extrema and divisions by positive quantities. The Lean statements are over real lengths and prove existence, feasibility and optimum; separate rational-type closure and bit-complexity theorems are not claimed.
- Arithmetic/storage complexity is proved at the algorithm-description level. The accumulator traversal is formalized, but a cost semantics and machine-code correctness theorem for Python are not supplied.
- Exact finite computational checks and the rejected-hardness LP certificate are verification evidence, not numbered mathematical claims of the Lean target paper.
- No theorem here solves noisy fitting or unknown-topology inference. Novelty searches support further review but do not certify historical priority.

No compilation, kernel check, actual axiom audit, Comparator or NanoDa run was performed. The package is an independently source-reviewed **proof draft**.
