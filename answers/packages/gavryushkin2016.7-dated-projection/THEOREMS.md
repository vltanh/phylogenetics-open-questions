# Formal scope

Lean proves the weak-ultrametric clamp, coordinate selection and chain bounds, spectral projection certificate, scalar ray inequality and the cutoff minimization theorem for finite nonempty clades satisfying the path identity. The paper constructs the support tree, spectral map and event selections, uses the cited CAT(0) geometry and translates the clade objective back to metric distance. The algorithm, uniqueness of the schedule and bit complexity are manuscript arguments.

| Paper | Lean | Geometric inputs |
|---|---|---|
| Theorem 1 | `dated_isTimeTree`, `dated_fixed_iff`, `dated_composition`, `selected_dist_le`, `chain_contraction` | Strict event order gives an injective selector. Boundary identifications and path lengths use the chamber model. |
| Lemma 2 and Theorem 3 | `integrated_diagonal_order`, `matrix_projection_pythagoras`, `spectral_projection_certificate`, `spectral_unique_nearest` | The spectral map is injective, attains the chord on the common support and bounds the feasible diagonals. |
| Lemma 4 and Theorem 5 | `ray_identity_concavity`, `concave_coordinate_feasibility`, `product_geodesic_sq` | The leaf-ray formula and ambient CAT(0) inequality yield the scalar inequality. |
| Corollary 6 | `product_distance_zero_dates`, `retraction_objective` | Product convexity and existence of barycentres are geometric inputs. |
| Theorem 7 | `split_residual`, `level_nested`, `cut_schedule`, `loss_integral`, `joint_minimum` | Each root path partitions the age interval. Clade minima and the squared loss are explicit. The tree traversal and exact search are implemented in Python. |

The matrix proof separates the diagonal and off-diagonal squares and uses spectral injectivity. For adjustable dates, charge_bound bounds the excess discount for each clade. Summing and using the ancestral path bound proves level_nested. A left limit of minimizers gives a schedule in cut_schedule. The indicator integrals in loss_integral establish the exact loss formula. The combined joint_minimum theorem instantiates the schedule with actual minima over descendant labels.

The [comparison configuration](lean/palomar/DatedProjection/comparator.json) lists the targets. The Challenge uses the canonical definitions in its own namespace. The Solution replays the proof modules from Mathlib.
