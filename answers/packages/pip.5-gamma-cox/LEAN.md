# Lean and Palomar draft

`lean/GammaCoxPIP/Core.lean` defines the finite rooted tree, leaf observations, stationary substitution kernels, deletion and gap pruning, MRCA transfer, independent gamma law, coefficient transform, and partition sums. The finite kernels stand for the substitution matrices at edge endpoints. The proof of column factorization starts from origin weights after integrating the within-edge birth position. The manuscript proves the point-process construction, pruning probabilities, variation in the Poisson count, and the arithmetic complexity directly.

Both `Challenge.lean` and `Solution.lean` carry the same five unfinished targets.

| Draft declaration | Manuscript |
| --- | --- |
| `column_factorization` | Theorem 1, origin sum equals the MRCA factor |
| `tilted_moment` | Theorem 2, moment after exponential tilt |
| `message_degree_and_sign` | Theorem 2, degree bound and nonnegative coefficients |
| `exact_likelihood` | Theorem 2, unconditional alignment likelihood |
| `concatenate_blocks` | Corollary 3, boundary recursion equals the weak-endpoint sum |

Mathlib's gamma measure uses the shape–rate convention. The block theorem expresses the equality with the sum of products over all weak endpoint vectors. Lean elaboration, proof checking, Comparator and NanoDa are deferred. No axioms are added. The toolchain and all dependency revisions are pinned in the project files.
