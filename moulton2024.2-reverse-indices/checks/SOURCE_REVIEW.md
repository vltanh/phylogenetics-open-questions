# Source review and verification boundary

**Reviewed:** 29 November 2026 (America/Chicago). **Method:** manual mathematical and Lean-source review, plus exact Python checks. **Lean compilation:** not performed.

The review covered `lean/ReverseIndices/Defs.lean`, `Main.lean`, and `Applications.lean`. A separate agent read the definitions and proof arguments independently. No mathematical blocker was found. This record does not certify elaboration, tactic success, or kernel acceptance.

## Statement-to-proof review

| Mathematical content | Lean declarations and review conclusion |
| --- | --- |
| Finite side mass and completeness | `mass_add_compl`, `local_mass`, `local_mix_mass`: complement sums and support determine the mass of a weighted lift. |
| Complete supported reverse rows | `normalized_local`, `reverse_local`, `reverse_nonnegative`: the nonzero branch divides by actual side mass; the zero branch uses a nonempty-side uniform row. |
| Nonnegative exact reconstruction | `zero_mass_nonnegative`, `reverse_scaled`, `reverse_mix`, `probability_disintegration`: no cancellation can occur on a nonnegative zero-mass side. |
| Complete signed criterion and fibers | `lift_forces_mass`, `lift_forces_side`, `lift_unique_nonzero`, `lift_unique_compl_nonzero`, `signed_disintegration_iff`, `zero_fiber`, `one_fiber`: restriction and mass force every nonzero-side coordinate; zero multipliers erase exactly the free side. |
| Fixed half-lift | `half_lift_range`, `half_inverse_formula`: both side masses must be $1/2$, so no singular normalization occurs. Uniqueness follows from the nonzero-mass lemmas. |
| Signed affine alternative | `affine_local`, `affine_combination`, `affine_balanced`, `affine_reconstruction`: the uniform correction restores row sum one, preserves affine combinations, agrees with the inverse on balanced rows, and retains enough information with the side mass to recover the original restriction. It is not asserted to be a positive or unconditional half-inverse. |
| Index-level completeness and linearity | `score_complete`, `score_linear`, `cluster_local`, `cluster_nonnegative`, `cluster_kernel_complete`, `cluster_kernel_linear`: the explicit full-cluster convention and finite sum interchange transfer row properties to all cluster weightings. |
| Positive midpoint obstruction | `point_local`, `linear_map_midpoint`, `no_positive_midpoint_inverse`: two distinct point masses on the selected side force the image of an outside point mass to be zero in every coordinate, contradicting its total mass one. Only midpoint identities for pairs of point masses are used, so the obstruction applies to affine maps defined on the probability simplex. |
| Existing named indices | `reverse_fp`, `shapley_side_mass`, `reverse_shapley`, `shapley_formula`: the source coefficients expand literally and normalize to uniform side rows. |
| Generalized Pauplin application | `incident_cut_side`, `pauplin_side_mass`, `source_factor`, `right_inverse_cut_constraint`, `source_half_mass`, `source_reverse_formula`: each crossing pair contributes once to either side; the published double sum factors through the actual inverse row sums. |

## Fidelity checks

`cutCoeff` is the literal 0–1 separation coefficient. `cutMatrix` uses those coefficients, and `sourcePauplin` is the nested right-inverse formula, rather than a substituted arbitrary complete row. The hypothesis `cutMatrix * R = 1` is the actual source condition. Its unit-cut consequence is proved, not assumed. The nonloop endpoint assumption gives exactly one endpoint on either side of a crossing pair. The resulting side-mass identity does not assume circularity, nonnegativity, or the desired inverse formula.

The signed reconstruction theorem explicitly tests vanishing restrictions on zero-mass sides. It does not assume exact reconstruction as a hypothesis. Conversely, the uniqueness lemmas appropriately take an existing lift as their input and derive its forced parameter and coefficients.

`clusterRow` explicitly chooses a uniform row for the full cluster and otherwise uses `reverseRow`. Its locality, nonnegativity, completeness and weight-linearity are proved. The manuscript and implementation associate each proper cluster with its complementary split; no assertion that this association recovers information about the full cluster is made.

## Exact executable checks

The following commands were run from the question directory:

```sh
python checks/verify.py
python checks/reverse.py checks/example.json
```

Observed verification counts:

| Check | Count |
| --- | ---: |
| Sampled complete row cases on 2–8 taxa, exact rational arithmetic | 560 |
| Signed singular cases where the exact criterion correctly rejects reconstruction | 24 |
| Actual invertible cut matrices checked | 8 |
| Literal generalized Pauplin rows checked | 101 |
| Source rows with at least one negative coefficient | 46 |

The source matrices include full circular systems on 3–7 taxa and the triangle-with-attached-leaves omitted-pair family on 5–7 taxa. The check constructs the cut matrices, computes inverses by rational elimination, verifies the right-inverse identity, evaluates the literal nested source sum, and tests completeness, side masses, and exact local inversion. The example also exercises complementary clusters and the full-cluster convention.

These bounded checks support implementation and source correspondence. They are not proofs of all finite cases and are not Lean execution. The Palomar challenge/solution interfaces, target declarations, manifests, and archive are prepared separately by the coordinating agent; their packaging checks must be reported from the actual final package, not inferred from this source review.
