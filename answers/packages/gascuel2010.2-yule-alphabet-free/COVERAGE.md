# Paper-to-Lean coverage

The Lean library proves the finite join lemmas and the algebraic certificates for the error barrier. The all-time accuracy bound in Theorem 3 uses the random Yule tree at a fixed time, averaged over its leaf count.

| Paper part | Lean target | Status |
|---|---|---|
| Join symmetry | `YuleFitchChallenge.join_comm` | Proved |
| True singleton ensures membership | `join_singleton_mem` | Proved |
| Singleton join equality | `join_singleton_eq` | Proved |
| Lemma 1, root exclusion implication | `exclude_implies_two_bad` | Proved |
| Lemma 1, non-singleton implication | `nonsingleton_implies_union` | Proved |
| Proposition 4, parabola maximum | `rectangular_parabola` | Proved |
| Theorem 3, exact barrier identities | `barrier_equations` | Proved |
| Proposition 4, optimality in rectangle family | `rectangular_certificate_optimal` | Proved |
| Theorem 3, analytic bound range | `boundBad_range` | Proved |
| Theorem 3, root identity | `boundBad_root` | Proved |
| Eq. (1), multitype Yule Kolmogorov equation | No kernel target | Classical branching-process lemma used in paper |
| Eq. (2), stochastic event inequalities | Lean proves the set implications. The paper supplies the probability estimates. | Partial |
| Theorem 3, all-time ODE supersolution and accuracy bridge | No kernel target | Classical comparison principle used in paper |

Li (2011, Section 5.2) derives multistate Yule Kolmogorov recurrences for symmetric models. The manuscript uses a bound on the total exit rate of each state.
