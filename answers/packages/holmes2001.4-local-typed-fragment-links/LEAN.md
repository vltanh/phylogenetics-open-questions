# Lean and Palomar

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile pins all transitive dependencies. The Solution proves all six targets. The pinned build, axiom audit and Comparator checks passed with Lean, NanoDa and verified con-ron. The Challenge is the corresponding exercise with six open proofs.

| Solution declaration | Manuscript statement |
| --- | --- |
| `marked_birth_balance` | Per-slot birth and reverse deletion balance in §2 |
| `emitting_row_sum` | Normalization of Equation 2 with the terminal probability |
| `shared_class_fragment` | Equation 1, including a single class draw for all columns |
| `affine_gap_run` | Theorem 2 after factoring out the common stationary letter emission |
| `invert_gap_length_pgf` | Proposition 1's pointwise inversion for the positive-integer gap law |
| `covariance_of_shared_rate` | Proposition 2's covariance-to-variance identity |

The formalization starts from a supplied token HMM and induced letter emission laws. The marked-process probability law, tree-HMM construction, path correspondence, prefix-grid cost, generating-function coefficient identification and strict binary covariance example are proved in the manuscript. The standalone archive contains the Lean sources, pinned versions, Comparator targets, checks and manuscript.
