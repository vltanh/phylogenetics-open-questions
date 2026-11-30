# Status

- **Original question `roch2021.2`: Partial.**
- **Restricted all-height reconstruction theorems: Claimed.**
- **Lean: mathematically and source-reviewed, uncompiled proof drafts.**

## Established

For exact observations on complete binary trees, identical three-state
symmetric edge channels and ordinary Fitch merging with uniform root ties:

1. Every `theta` in `[19/25,61/80]` has accuracy at least `9/20` at every height.
2. Every `theta >=19/25` up to 1 has a positive accuracy advantage bounded away
   from chance over all heights. Equivalently, conservation `q >=21/25` suffices.
3. Linear instability is not necessary: at `theta=19/25`, `theta*kappa<1`
   but the explicit advantage holds.
4. At the old linear critical point `theta=1/kappa`, accuracy is also at least
   `9/20` at every height.

The explicit 45% lower bound is restricted to the certified interval. The
result for larger theta uses the prior algebraic sufficient theorem and gives
an existential positive advantage. No monotonicity claim is assumed.

## Remaining

- The true sharp global boundary and nonreconstruction below it.
- Convergence or full classification of informative orbits.
- Other alphabet sizes, unequal edges and arbitrary cutsets or tree shapes.
- Lean elaboration/kernel replay, executed axiom checks, Comparator, NanoDa
  and specialist review.

The continuation closes the equality case at the *linear* boundary and proves
that boundary is not the global transition. The original wider question
remains Partial. Prior recurrences and numerical observations are credited
to Yang et al.; no external submission or acceptance is claimed.
