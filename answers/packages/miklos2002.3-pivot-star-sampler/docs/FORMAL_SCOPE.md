# Formal scope

| Manuscript step | Lean declarations |
| --- | --- |
| Branch families | `extinct_family_factor` sums the geometric weights of consecutive invisible families. |
| Marked projection | `marked_consumption` counts the letters emitted at each leaf by the actual survivor and newborn masks. |
| Pivot and joint factorization | `pivot_factorization` and `augmented_weight` identify the target from the pivot relation and conditional trace factors. |
| Countable-state ancestor chain | `kernel_law`, `detailed_balance`, and `kernel_minorization` give a stochastic reversible transition and the uniform lower bound by the target mass. |
| Convergence and trace refresh | `tv_convergence` gives the geometric total variation bound for probability masses on a countable state space. `augmented_balance` gives detailed balance after conditional refresh, and `tv_trace_refresh` preserves total variation when both ancestor laws use the same refresh. |

The manuscript derives the pivot relation from TKF91 reversibility, proves the exact branch recursion and stochastic traceback, identifies the marked path law and analyzes iteration cost. The executable checks exercise branch likelihoods and trace probabilities, the finite restricted Metropolis matrix, and the equality between marked state recursions and independently summed visible family partitions. Lean treats the pivot relation and the branch conditional law as hypotheses. Its mask theorem counts consumption along the projection.

The standalone Comparator checks the displayed statements against the Solution declarations. The Solution uses the standard axioms audited in `scripts/Audit.lean`.
