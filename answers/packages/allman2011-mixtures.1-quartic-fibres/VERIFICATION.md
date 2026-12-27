# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Lean verifies the observable table, regular inverse and bound, exact six-preimage witness and scalar lemmas for the exceptional cases. The global finite-fibre theorem uses manuscript arguments for reciprocal parametrization, case assembly and interval continuity. The global bound has no end-to-end Lean proof.

## Statement map

| Paper | Main Lean declarations |
|---|---|
| Lemma 1, complete Fourier table | `fourier_table`, `observable_complete` |
| Minor and covariance factorizations | `delta_factor`, `covariance_factor`, `nonzero_delta_excludes_zero_weight` |
| Theorem 2, complete inverse | `nonzero_candidate`, `decode_inverse`, `decode_forward`, `decode_encode`, `decode_nonzero`, `regular_fibre_enumeration` |
| Theorem 3, regular eight bound | `quartic_degree`, `regular_finite_fibre_bound`, `regular_fibre_list_bound` |
| Theorem 4, exact six witness | `sample_regular`, `sample_quartic`, `sample_roots`, `candidate_observations`, `candidate_biological_iff`, `six_distinct`, `six_preimages_exact`, `six_full_fourier_preimages`, `witness_interior` |

| Theorem 5, intermediate steps | `reciprocal_pair`, `opposite_moment`, `singular_affine`, `opposite_root_bound`, `affine_corner`, `rank_one_minimum`, `singular_weights`, `rank_one_box` |

The reciprocal-pair lemma solves the centered mean equations. Opposite moments give the quartic. The coefficient conditions for an identically zero quartic force affine products when the observed endpoints straddle the mean. The box lemma reduces a separately affine function to a corner, and the corner inequality compares the simultaneous and split assignments. The continuity argument uses real intervals in the paper.

The exact checker compares reconstructed tuples using the original observable map. It exercises singular fibres with different internal weights and positive or zero branch lengths.
