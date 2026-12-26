# Lean and Palomar

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile pins transitive dependencies. Lean, NanoDa and verified con-ron accepted all eight Solution targets. The transitive axiom scan uses only permitted standard axioms. The Challenge contains the original theorem statements.

| Lean declaration | Manuscript statement |
| --- | --- |
| `projection_appends` | Theorem 1, projection commutes with concatenation on each tip |
| `positive_fragments_keep_null_emissions` | Theorem 1, positive token length preserves the silent coefficient |
| `project_signed_convolution` | Theorem 1, termwise equality after projecting prefix and suffix emissions |
| `group_by_partition` | Theorem 1, regroup the signed factors by the tips' homology partition |
| `divide_out_silent_mass` | Theorem 1, solve for the scalar value using the positive null coefficient |
| `scalar_prefix_uniqueness` | Theorem 1, finitely many nonzero advances determine one scalar per prefix |
| `pair_axis_generating_identity` | Proposition 1, compound geometric fragment length transform |
| `fixed_unit_coefficient_obstruction` | Proposition 1, the two successive pair-axis ratios disagree |

The signed token identity from the source and the branch-model construction remain paper-level. The standalone Lean project gives their finite algebraic projection and scalar recursion, using the supplied signed factors. Complexity, overflow-symbol bookkeeping, and PGF coefficient extraction also remain at paper level. The archive contains the same statements, manifest, pinned dependencies, manuscript and reference checks.
