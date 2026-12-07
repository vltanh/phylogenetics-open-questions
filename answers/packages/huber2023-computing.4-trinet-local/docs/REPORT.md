# Verification and scope

The manuscript uses fully expanded rooted cacti for stable-ancestor restrictions. The input and output of the polynomial solver use the compressed source convention, including hybrid leaves. When a lock crosses an ordinary graft, its two-label branch retains the prescribed binet. At a connected block the executable breaks medoid ties by profile order. The mathematical correspondence retains all medoids.

The minimum-information rule caps the candidate rank at the smallest input rank. The ordinary rule fixes unanimous informative trinets, and the strict rule also fixes unanimous stars. The MinILC equivalence and NP-completeness apply to the ordinary rule. The strict free-cell algorithm is parameterized by the disputed cells. The ordinary rule also has an XP bound in that parameter.

| Registered Lean result | Scope |
| --- | --- |
| `unanimous_local` | The common branch of the local recursion returns the shared graph up to isomorphism, given uniqueness of the full-block restriction of one voter. |
| `input_admissible`, `optimal_exists` | A least-rank voter is feasible in either mode, and the score attains a minimum. |
| `optimal_extras_le_disputed` | Every optimum has at most as many extra informative cells as disputed cells, given that a voter's induced trinet has a well-defined star status. |
| `resolvedCount_eq_extras_add_locks`, `minimum_tree_of_feasible_equivalence` | The informative count is the sum of the extra count and the fixed lock count. This identifies minimizers with MinILC minimizers when the two tree feasibility predicates coincide. |
| `finite_tables_of_encoding` | Free cells determine admissible networks up to label-preserving isomorphism, given a compatible complete coding by `Fin 84` that determines each valid network. |

The structural proof of nested restriction and uniqueness, the local recursion's existence and lock preservation, its BUILD specialization, the equality of the tree feasibility predicates, the complete trinet coding, and the hardness and running-time claims are manuscript results.

The finite executable checks cover complete four-taxon tables, nested restrictions, independent tree BUILD, informative locks, and minimum-information and protected-star optima. The independent path oracle computes stable ancestors by intersecting every directed path to each selected leaf. It uses labelled graph isomorphism to compare direct and nested restrictions on generated cacti and to inspect the local rule. A crossing-lock fixture requires a reticulate binet at an ordinary graft, and small-profile fixtures check unanimous and conflicting binets.

The standalone archive builds with the pinned Lean and Mathlib revisions. The audit verifies the library and Solution axioms. The registration uses the Lean kernel, NanoDa and verified Con-Ron.
