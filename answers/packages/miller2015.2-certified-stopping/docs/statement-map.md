# Paper–Lean statement and proof map

All declarations below are in namespace `CertifiedStopping`. The canonical proof modules
are in `lean/CertifiedStopping/`; the standalone Solution replays them verbatim, and the
Challenge copies the shared definitions and the exact selected theorem signatures. The
synchronization script checks this source equality; Lean has not been elaborated.

| Paper result | Canonical declarations | Proof and exact boundary |
| --- | --- | --- |
| Theorem 1, every-path certificate | `certificate_quadratic`, `quadratic_implies_radius`, `certified_distance`, `sturm_certified_distance` | Actual finite weighted objectives and couplings; `2r² <= g+2rw` follows from the two lower quadratic bounds and the four-point summation. `b` is required to minimize the target objective, not assumed to satisfy the conclusion. Arbitrary stopping is logical specialization of a pointwise universal statement. |
| Lemma 2, weighted binary lower model | `coefficient_nonneg`, `coefficient_total`, `blend_is_law`, `risk_node`, `blend_minorant`, `gap_nonneg` | Induction on a finite binary aggregation tree. Its actual leaf weights, center, and credit are recursively defined. No empirical barycenter or presumed error bound is an input. |
| Lemma 2, sequential formulas | `sturm_weights`, `sturm_credit` | Counts and accumulated online credit agree with the recursive weighted tree. Lean's index `n` represents `n+1` observations; the paper uses observation count `k>=1`. |
| Lemma 3, classical variance inequality | `weighted_affine_sum`, `risk_convex_sq`, `mean_variance` | Sum CAT(0) convexity with the target weights and use global minimization. The proof selects an explicit positive interpolation fraction in a contradiction argument; the paper explains the equivalent limit argument. |
| Lemma 4, transport of contrasts | `coupling_left`, `coupling_right`, `coupling_difference`, `transport_nonneg`, `coupled_contrast` | Direct finite matrix summation using the actual marginal equalities and nonnegative entries. |
| Proposition 5, exact tolerance and comparison | `radius_quadratic`, `radius_ge_transport`, `radius_le_iff`, `radius_better_than_triangle` | Real quadratic identity, nonnegative square root, and factorization. Valid for real tolerance, with nonnegative gap and transport. |
| Corollary 6, outward bounds | `certified_enclosure`, `certified_tolerance` | Replace the actual gap and transport by proved upper bounds, then use the quadratic predicate. No claim that approximate geodesic steps automatically satisfy the exact recurrence. |
| Theorem 7, positive-gap sharp example | `all_pairs_attained`, `positive_gap_sharp_example` | Assembled witness contains normalized finite laws, minimization over all nonnegative tripod radii, a valid transport matrix, its exact cost, a lower bound for every other coupling, the actual two-step path, gap, exact distance, and positive path mass. |
| Theorem 7, geometric calculations | `star_path_center`, `star_path_credit`, `star_risk_increment`, `star_population_minimum`, `star_law`, `star_plan_coupling`, `star_transport_cost`, `star_gap_value`, `star_sharp_radius`, `star_positive_path_mass` | Concrete tripod distance and interpolation formulas, not abstract arithmetic parameters without a realizing metric example. The credit identity is the normalized online recurrence for three observations. |
| Theorem 7, optimality of transport | `coupling_potential_lower`, `star_radial_lipschitz`, `star_transport_optimal` | The radial coordinate is an explicit finite dual witness. The lower bound holds for every coupling, so the constructed plan attains the true transport infimum. |
| Theorem 7, gap-zero boundary | `line_risk_identity`, `line_mean`, `line_law`, `line_plan`, `line_cost`, `line_all_coupling_cost`, `radius_zero_gap`, `zero_gap_sharp_example` | The two-point line law has actual mean zero; a singleton empirical law forces the coupling and gives exact cost and error `w`, zero gap, and a positive sampling weight. Includes `w=0`. |
| Unnumbered eventual-acceptance discussion | `radius_tendsto_zero`, `risk_credit_radius_tendsto_zero`, `eventual_tolerance` | Scalar deterministic limit calculation is included. The laws of large numbers and their bounded-hull/Cesàro bridge to the hypotheses are cited and explained background, not a newly formalized probability construction. |

## Shared definitions

`Geometry` records a nonnegative symmetric distance with self-distance zero and triangle
inequality, plus a mixing operation satisfying squared-distance convexity and the standard
four-point inequality. Those are the cited CAT(0) hypotheses. No certificate, variance
inequality, law of large numbers, or mean convergence theorem is a field of this structure.
The certificate theorem thus also covers any realization of this interface; the standard
Hadamard/BHV realization and finite-mean existence are external mathematical background.

`Law` contains actual points and real weights. `IsLaw` asserts nonnegativity and total mass
one. `IsMean` is the actual universal minimization predicate. `IsCoupling` contains entry
nonnegativity and both families of marginal equations. `risk` and `transportCost` are finite
sums. `Blend`, `coefficient`, `center`, and `credit` define an actual finite computation.

Tripod coordinates use `Ray × ℝ` for elementary expansion. **Every population-minimum and
Lipschitz statement explicitly restricts the radius to be nonnegative.** No mean predicate
over negative-radius points is asserted. The standard quotient identifying all zero-radius
coordinates, the fact that this is a CAT(0) tripod, and its BHV embedding are credited
background. The concrete objective expansions and transport optimality are proved in the draft.

## Claims outside the Lean draft

The Python program is independently checked against exact star objectives and means; it is
not generated from Lean. The sparse-plan shipment count and oracle-operation count have the
paper's elementary argument and source review, but no separate extracted-program or complexity
formalization. They do not assert polynomial bit complexity or a general BHV oracle implementation.
Sampling independence, positive-product event interpretation, and standard probabilistic
convergence are cited background. Every numbered mathematical result has the draft proof
components stated above, with these same boundaries in the paper.
