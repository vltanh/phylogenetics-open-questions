# Lean and Palomar

The toolchain is `leanprover/lean4:v4.37.0-rc1` and Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile pins the transitive dependencies. Lean and Comparator compilation are deferred. Four explicit Solution proofs are unfinished. The Challenge deliberately leaves all seven proofs open.

| Draft declaration | Paper alignment |
| --- | --- |
| `f84_reversible` | Equation 1 and the reversibility argument in §2 |
| `local_sem_bound` | Theorem 1 with Eq. 2, finite states, positive branch times and known pattern masks, rates and weights |
| `independent_edge_maximization` | Branchwise finite-grid maximization in Theorem 1, with a supplied maximizer for each edge |
| `posterior_path` | Equation 3 once the tree Markov factorization is supplied |
| `bounded_binary_walk` | Two-sided traversal bound in Theorem 2, before multiplication by pattern and cut counts |
| `certified_continuous_gain` | Upper bound in Theorem 3, using the branchwise Lipschitz and score-enclosure hypotheses |
| `strict_guard` | Strict likelihood improvement from Theorems 1 and 3 |

The main bound uses the edge lists determined by the four native replacement terms and the common retained edges. The legal binary-tree and move-enumeration contracts are stated in the paper. Deriving the separator factorization, the end-to-end arithmetic complexity, the F84 Lipschitz constant, and finite-grid termination in Lean remains open. No added axioms appear in the draft. The standalone archive includes the same draft source, manifest, Comparator target list, paper, and checks.
