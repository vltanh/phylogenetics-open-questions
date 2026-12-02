# Lean and Palomar

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile pins transitive dependencies. Lean and Comparator compilation are deferred. Eight Solution proofs remain explicit placeholders.

| Draft declaration | Manuscript statement |
| --- | --- |
| `transition_positive` | §2, the entries of Table 1 are positive at positive exposure |
| `gap_weight_reversal` | Theorem 1, reversal swaps gap counts without changing their total path weight |
| `homology_weight_reversal` | Theorem 1, transpose the specified matching and preserve its interval factors |
| `normalizer_reversal` | Theorem 1, positivity and symmetry of the fixed-length anchored path normalizer |
| `letter_factor_reversal` | Theorem 2, the stationary-letter edge ratio is invariant under orientation |
| `edge_factor_reversal` | Theorem 2, the bridge and each matched substitution ratio reverse together |
| `nni_swap_involution` | §4, the labelled attachment and time-permutation witness reverses itself |
| `affected_bridge_cancellation` | Theorem 3, changed-edge proposal weights cancel in the Hastings ratio |

Lean uses one-based residue indices and the same invisible flanking match states. It defines weights by finite sums over state paths. The paper supplies the efficient dynamic program and the generating-function proof of reversal. The forest construction, graph form of the NNI move, conditional model propriety and ergodicity arguments remain paper-level. The standalone archive includes the manuscript, reference checks, pinned dependencies and statement pair.
