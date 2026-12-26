# Mathematical and formal scope

 The independent Challenge deliberately contains one proof hole for each target. An enforcing transitive axiom-audit script is supplied but unrun.

## Correspondence

All rational mathematical objects are defined in `lean/GlobalSymmetry/Defs.lean`. The complete canonical definition block is copied into the Mathlib-only Challenge under the same names. The Solution imports the proved library and restates the Challenge headers verbatim. `checks/sync_interfaces.py` regenerates both interfaces.

| Paper | Exact declarations | Meaning |
|---|---|---|
| Theorem 1 | `asymmetry_zero_iff`, `simultaneous_symmetry_iff` | Full Frobenius square sum is zero exactly when every relevant matrix is symmetric. |
| Theorem 1 | `orbit_energy`, `orbit_feasibility`, `orbit_scores` | Literal relabelling identity; zero feasibility and the entire attainable-score set are invariant. Equality of finite minima follows from equality of these sets. |
| Theorem 1 | `joint_weight_relabel`, `tree_leaf_law_invariant` | Actual general Markov tree-product weight, `pi_root * product(Q_edge/pi_parent)`, and full leaf-law marginalization. The generic sum-reindex lemma is not the only model bridge. |
| Theorem 2 | `symmetric_endpoint_marginals`, `symmetry_forces_alignment` | Joint-matrix symmetry and actual consistent marginals force alignment to an observed anchor on a connected graph. |
| Theorem 2 | `anchored_alignment_unique`, `distinct_marginal_criterion` | Injective marginal entries give a unique candidate; an observed-fixed symmetric representative exists iff the candidate passes the actual edge tests. Matching equal marginal multisets is elementary finite matching background. |
| Theorem 3 | `value_lower`, `value_attained`, `bellman_exact`, `all_root_exact` | Actual recursive finite-rooted-tree `Problem`, literal admissible `Config`, energy and bottom-up minimum, with attaining configuration. Applies to every rooted problem. |
| Theorem 3 | `remove_incoming`, `directed_work_bound` | The exact total-minus-one-message identity and the arithmetic bound on `2 sum_edges |D_u||D_v|`. |
| Theorem 4 | `fixture_coefficients`, `fixture_polynomial` | Literal displayed four-state matrices, all 576 gauge pairs, exact coefficient inequalities and the polynomial identity. |
| Theorem 4 | `fixture_global_and_local`, `fixture_probability_matrices` | Uniform global/coordinate gaps on `[0,1]`; strict positivity and compatible normalized marginals on `(0,1)`. |
| Theorem 4 | `unbounded_local_ratio` | Explicit rational parameter for every requested ratio, with positive global value. |

The fixture theorem uses the integer numerator matrices. Dividing every joint matrix by 400 divides every quadratic score and gap by 160000. All paper, Python and Lean formulas use the full double sum; upper-triangle constants are not mixed in.

## Formal boundary

The numbered finite mathematical statements are represented by the above declarations. The following are not separately kernel-verified program claims:

- Parsing and verifying a graph and converting each component to the inductive rooted `Problem` representation.
- The Python postorder/preorder schedule, backpointer encoding, and graph-to-rose correspondence. The implementation is checked against independent exhaustive minimization and its local Bellman certificate is replayed.
- The claim that a supplied compatible positive tree parameterization is a normalized general Markov probability distribution. The product formula is explicitly defined and its relabelling/marginal identity is proved; normalization is standard model background.
- Bit complexity, wall-clock performance, direct cost-construction runtime, continuous NSGTR fitting, and empirical inference properties.
- Statistical estimation, true biological-label identifiability, continuous-time embeddability, calibrated p-values or power.

The table count is a count of candidate evaluations after cost tables exist. Every directed table is computed once by the supplied scheduler. Showing that its exact Python steps refine the Lean recurrence is a documented tested correspondence, not an asserted formal verification of Python.

## Pending checks

`lake build`, `lake env lean scripts/Audit.lean`, Comparator and NanoDa remain unrun. Source review cannot establish that the draft elaborates or that the finite `decide` certificate fits a chosen execution budget. Those are explicit remaining checks before treating the package as a kernel-certified result.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
