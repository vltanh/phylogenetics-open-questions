# Paper-to-source coverage

Every numbered manuscript result has concrete source-level counterparts.
All 33 original targets compile and pass both kernels. The 22 explicit definitions and three `CladeTree` projections are fixed copied definitions, not definition holes; literal synchronization and recursive dependency comparison check them. The structure declaration is copied literally and checked by the source audit. Names below are in namespace `SparseClades`;
the independent exported copies use namespace `SparseCladesChallenge`.
Challenge and Solution both import only Mathlib. The Solution contains the
complete canonical proof bodies with their local declarations; the source audit
checks this literal replay after removing imports and renaming the namespace.

| Paper result | Declarations / model |
| --- | --- |
| Theorem 1, original terms and grouping | `source_term_iff`, `grouped_identity`, `range_bound_iff` |
| Theorem 1, sparse support and absent keys | `support_reduction`, `missing_bucket_zero`, `pass_iff_sparse`, `pass_support_iff`, `hybrid_support_eq` |
| Theorem 1, resource accounting | `bucket_count_bound`, `coordinate_update_bound`, `profile_support_bound` |
| Lemma 2, perturbation and sharpness | `coefficient_abs_le_one`, `invariant_sub`, `invariant_error_bound`, `sharp_single_clade` |
| Lemma 2, actual tree profiles | `CladeTree`, `empirical`, `treeScore`, `empirical_score`, `tree_score_bound` |
| Theorem 3, hierarchy and anchors | `compatible_symm`, `conflict_filter_laminar`, `conflict_filter_eq`, `hybrid_laminar`, `anchors_retained` |
| Theorem 4, recovery | `threshold_sound`, `positive_observed`, `zero_passes`, `gap_rejects`, `preliminary_exact`, `hybrid_exact` |
| Theorem 5, finite weighted calibration | `simultaneous_second_moment_bound`, `simultaneous_budget_bound` |
| Theorem 6, locus averaging | `sum_second_moment_identity`, `uncorrelated_sum_bound`, `uncorrelated_average_bound` |

## Explicit interpretation boundaries

1. The standard laminar-family/rooted-tree correspondence and `n−2` binary-tree
   clade count are background. `CladeTree` is the concrete finite cluster model;
   no graph parser or graph-equivalence theorem is claimed.
2. The biological conditions in Theorem 4 are exactly the zero-invariant,
   high-frequency and generic-separation properties from the published source.
   They are explicit hypotheses, not concealed axioms or a redefinition of
   successful inference. The full continuous-time MSC is not constructed.
3. Population tables in `hybrid_exact` use the full universe. Only empirical
   tables are restricted by `hybrid_support_eq` to their positive support.
4. The numbered finite-moment theorems are formalized at the level of actual
   weighted finite outcomes. The independent sampling product-law instantiation,
   counting the fixed full family of tests, Hoeffding and the almost-sure
   asymptotic corollary are mathematical applications in the text, outside the
   supplied Lean development.
5. The exact four-taxon MSC table and prototype comparisons are independently
   calculated in Python. They are examples/checks, not imported Lean axioms.
6. The resource theorem counts bucket-coordinate additions. The Python
   implementation, arbitrary-precision rational arithmetic, dictionary costs,
   and bitset runtime are not execution-time/refinement theorems in Lean.

All 33 original targets now compile and pass NanoDa and Lean. The enforcing whole-library audit checks 208 declarations with standard axioms only. Only deliberate Challenge placeholders remain; concrete biological interpretation boundaries above still apply.
