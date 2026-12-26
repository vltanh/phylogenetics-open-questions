# Cavender's confidence levels and their Lean proofs

Cavender's equation (3) estimates the total by taking the floor of the observed nonconstant count divided by three times the quartet coin probability. Equation (4) is the binomial confidence through the inclusive cutoff. The printed infimum (5) uses every trial number strictly above the observed count, and (7) gives the limiting Poisson confidence. For known totals, equation (6) is a separate calculation. The estimated-total model has a partially available first cell when the mean times four is nonintegral. Theorem 2 compares this cell with the first full cell. [Cavender, pp. 225 and 226](https://doi.org/10.1016/0025-5564(81)90087-0)

Anderson and Samuels' Theorem 2.3 orders adjacent binomial CDFs at fixed mean. Below the mean, its trial-number hypothesis holds throughout the printed domain because a nonzero distance from the mean to a smaller integer is at least one third. At and above the mean, strict decrease holds once the cutoff is in the support. The Poisson limit determines the infimum in the latter regime. [Anderson and Samuels, Sections 2.1 and 2.2](https://digicoll.lib.berkeley.edu/record/112999/files/math_s5_v1_article-01.pdf)

The Lean domains distinguish the printed trial counts from the floor model's full probability interval. They concern positive observed counts and nonnegative integer cutoffs. In the nonattainment statements, the infimum is approached as the trial count grows. The smoothing proof computes the derivative of the finite binomial CDF using the recursion for adjoining a Bernoulli trial. Mathlib's termwise Poisson limit supplies the convergence of the finite sum.

| Manuscript result | Lean declarations |
| --- | --- |
| Theorem 1, adjacent comparison and Poisson limit | `Dollo.adjacent_order`, `Dollo.poisson_limit` |
| Theorem 1, infima, attainment and cutoff | `Dollo.tail_exact`, `Dollo.floor_lower_equiv`, `Dollo.floor_nonattainment`, `Dollo.exact_confidences`, `Dollo.poisson_iff` |
| Theorem 2, clipped floor cell | `Dollo.capped_cell`, `Dollo.floor_dominance` |
| Theorem 3, first-order coefficient and second-order rate at the mean | Proof in the manuscript |

[The exact checks](../checks/verify.py) use rational binomial probabilities and enclosures for the Poisson CDF. [The axiom audit](../lean/scripts/Audit.lean) covers the library and Solution. The [Comparator configuration](../lean/palomar/Dollo/comparator.json) specifies the Solution declarations and permitted axioms.
