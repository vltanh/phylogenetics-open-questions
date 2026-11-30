# Paper-to-Lean coverage

Theorem 3 (all-time Fitch accuracy) has a complete *handwritten* mathematical proof in `docs/paper.md`. The finite set and polynomial certificates are represented in the uncompiled Lean draft. The continuous-time random-tree probability law is **not** a Lean definition; there is no false claim of an unconditional kernel proof of the full theorem.

| Paper part | Lean target | Status |
|---|---|---|
| Join symmetry | `YuleFitchChallenge.join_comm` | Draft |
| True singleton ensures membership | `join_singleton_mem` | Draft |
| Singleton join equality | `join_singleton_eq` | Draft |
| Lemma 1, root exclusion implication | `exclude_implies_two_bad` | Draft |
| Lemma 1, non-singleton implication | `nonsingleton_implies_union` | Draft |
| Proposition 4, parabola maximum | `rectangular_parabola` | Draft |
| Theorem 3, exact barrier identities | `barrier_equations` | Draft |
| Proposition 4, optimality in rectangle family | `rectangular_certificate_optimal` | Draft |
| Theorem 3, analytic bound range | `boundBad_range` | Draft |
| Theorem 3, root identity | `boundBad_root` | Draft |
| Eq. (1), multitype Yule Kolmogorov equation | No kernel target | Classical branching-process lemma used in paper |
| Eq. (2), stochastic event inequalities | Set events formally targeted; probability interpretation handwritten | Partial |
| Theorem 3, all-time ODE supersolution and accuracy bridge | No kernel target | Classical comparison principle used in paper |

All 10 Challenge/Solution headers are generated from the same `Finite.lean` source by `lean/sync_targets.py`, and the challenge imports only Mathlib. The Palomar metadata and comparator are *preparatory*; a successful compilation/Comparator run is not claimed. The manuscript's central Yule theorem must not be represented as fully Lean-verified until the missing differential-probability bridges are implemented.

Historical note: the multistate Yule Kolmogorov recurrences were developed for symmetric models by Li (2011, Section 5.2). This package claims neither that prior result nor a full CTMC/ODE Lean formalization. All-time accuracy is unconditioned on fixed leaf count.
