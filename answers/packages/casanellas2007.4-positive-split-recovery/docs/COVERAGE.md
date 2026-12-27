# Paper-to-Lean correspondence

The proof library is `lean/PositiveSplitRecovery/Main.lean`. Its concrete definitions are in `Defs.lean`.

| Paper | Formal targets |
| --- | --- |
| Lemma 1, linearity | `walsh_linear` |
| Lemma 1, involution | `walsh_double` |
| Lemma 1, constants and point masses | `walsh_constant`, `walsh_maskDelta` |
| Lemma 1, translation | `walsh_shift` |
| Theorem 2, domain and normalization | `spectrum_positive`, `spectrum_normalized` |
| Theorem 2, inverse identities | `recoverLog_spectrum`, `spectrum_recoverLog` |
| Theorem 2, injectivity | `spectrum_injective` |
| Theorem 3, exact support | `sparse_membership` |
| Theorem 3, support and sign | `admissible_sparse_membership` |
| Theorem 4, explicit finite-process transform | `flipProcess_transform`, `logProcess_spectrum` |
| Theorem 4, exact aggregate log recovery | `physical_recovery` |
| Theorem 4, nonnegative probability distribution | `logProcess_nonnegative`, `logProcess_mass` |
| Proposition 5, transition/eigenvalue inverses | `k3p_recovery`, `k3p_inverse` |
| Proposition 5, normalization and stochasticity | `k3p_probability_sum`, `k3p_stochastic_iff` |
| Proposition 5, three channel logs | `k3p_log_channels` |

The Challenge and standalone Solution both import Mathlib and define the same recursive cube and operations in the target namespace. The Solution contains the proofs. Local Comparator checks it against the Challenge.

The type `Cube d` is recursively `Unit`, then `Bool × Cube d`. Walsh butterfly, XOR, character signs, sparse-mask point masses, actual hidden-flip updates, exponential parameters, and explicit four-state probabilities are all defined. No inverse identity, spectral bridge, rank condition, or target result is supplied as an axiom or a hypothesis.

## Formal boundary

- The graph interpretation of a tree edge as a split mask and matrix-exponential interpretation of the standard CTMC are background, explicitly separate in the paper. The formal theorem covers any supplied finite mask list, a larger concrete algebraic domain, and recovers aggregated parameters for repeated masks.
- Fast-Walsh operation counts, floating-point stability, CLI refinement, and complexity of tree compatibility are not formal targets.
- The Python checks independently evaluate exact monomials, hidden assignments and inverse coordinates.
- The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
