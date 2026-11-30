# Status

- **Original question `roch2021.2`: Partial.**
- **Uniform three-state, equal-edge reconstruction theorem: Claimed.**
- **Formal proof status: source-reviewed, uncompiled draft.**

## Established in the draft

For the complete binary tree at every height, the same symmetric three-state
channel on each edge, exact leaf observations, and ordinary Fitch merging with
uniform final ties, the draft proves

```
theta * kappa > 1  ==>  exists eta > 0, forall n, RA_n(theta) >= 1/3 + eta.
```

The constant `kappa` is algebraically specified and approximately
`1.3116469401706352`. The proof includes the literal seven-set probability
recurrence, an invariant region, uniform blind attraction, and the finite-time
persistence argument needed to reach the all-height conclusion.

## Remaining questions

1. Nonreconstruction at or below `theta_star = 1/kappa`, including equality.
2. Convergence or full classification of the informative orbit.
3. Other alphabet sizes, unequal edge channels, and arbitrary cutsets or trees.
4. Lean elaboration and kernel replay, the executed axiom audit, Comparator,
   NanoDa, and specialist review.

Accordingly, `theta_star` is a sufficient boundary and the linear instability
value in this model. The draft does not claim an exact global phase transition.
Prior multistate recurrences and numerical thresholds are credited to Yang et
al.; the repository's previous two-state and other multistate questions are
separate work.
