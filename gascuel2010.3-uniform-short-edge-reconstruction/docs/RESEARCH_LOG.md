# Selection and mathematical checkpoint

## Selection

The top three untouched candidates were:

1. **gascuel2010.3**: the finite-state extension of the short-edge parsimony bound, with a separate Yule critical-ratio clause. Selected because a two-error induction could settle a uniform class without fixing tree size.
2. **gascuel2010.2**: the broader extension of Yule-tree parsimony reconstruction beyond two states. Not selected because its multistate differential system and existing 2020 progress require a different, longer analysis.
3. **yang2011.2**: convergence of the upper equilibrium threshold as the number of states grows. Not selected because finite computations do not establish the large-alphabet limit.

The exact selected catalogue wording is:

> Conjecture 2.4: for the r-state symmetric Poisson model, Proposition 2.1 generalizes to a lower bound 1 - c_r·ℓ+ on the probability that maximum parsimony reconstructs the root state, and Theorem 2.3 generalizes with the critical ratio λ/μ = 6 replaced by some constant c'_r > 0.

## Established route

For each true state at each subtree root, track failure of a correct singleton (`D`) and exclusion of the truth (`C`). Each edge transports a bound `x` to at most `p+(1-p)x`. Two conditionally independent child sets yield

```
Dnew ≤ cL(1-dR) + (1-dL)cR + dL dR
Cnew ≤ cL dR + dL cR - cL cR.
```

The coupled monotonicity uses `0≤c≤d≤1`; separate scalar substitution without this constraint would be unjustified. The invariant `D≤4p`, `C≤14p²` holds for `0≤p≤1/16`, with exact nonnegative polynomial certificates. Applying the merge once more gives `D≤2p+43p²`. A symmetric two-leaf model has `D=2p−p²`, so the linear coefficient 2 for unambiguous error is optimal.

A further effective exclusion statistic charges an excluded truth weight `1/2` for a singleton output and weight `1` otherwise. Its transported bound is `(1−p)c+p(1+d)/2`. The same merge envelope gives ordinary uniform-tie error at most `p+52p²`. Together with `D≤4p`, ordinary accuracy is at least `1−min(4p,p+52p²)`. A symmetric cherry has ordinary accuracy exactly `1−p`; the linear coefficient 1 is therefore optimal. Both sharpness results are formalized with an arbitrary positive tolerance for the edge-change probability.

The Markov channels may be nonsymmetric, reducible and heterogeneous across edges. The hypothesis bounds every row's conditional change probability. Binary branching and exact leaf observations are retained. Arbitrarily long unary chains are not covered by treating each small link as a binary split; such chains must first be composed into one edge channel.

## Earlier, weaker route retained as a checkpoint only

The simpler estimates `Cnew≤dL dR` and `Dnew≤cL+cR+dL dR` give the invariant `D≤5p`, `C≤36p²` for `p≤1/36`. This was superseded by the exact three-category envelope above and is not a separate submission claim.

## What is not resolved here

The exact multistate Yule critical ratio, limiting accuracy and transition behavior are not resolved here. High-birth consistency itself is known from Gascuel–Steel2020 and is not being claimed. The optimal finite-edge threshold and optimal higher-order coefficients are not settled here. The complete prior-work status of the Yule critical-ratio clause also requires the supplementary-appendix review. Priority of the finite-tree estimate still needs comparison with the inaccessible 2020 appendix; see `SOURCE_REVIEW.md`.

## Formal and computational scope

`rootLaw` performs the edge-state draws and independent Fitch merges. The finite probability calculus supports arbitrary real weights. The proof target is the actual error probability for that law, for every finite tree and alphabet.

The independent verifier checks 87,380 set pairs, 486 conditional models and 198,990 complete hidden-state histories. Its direct-history implementation observes only the leaf word before running Fitch; this independently checks the probabilistic recursion. Four polynomial identities are compared coefficient by coefficient, with additional rational checks at 1,001 parameter values. These checks do not prove unbounded-size theorems or certify Lean elaboration.
