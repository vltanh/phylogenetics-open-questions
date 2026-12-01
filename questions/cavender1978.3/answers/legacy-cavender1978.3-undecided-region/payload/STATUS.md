# Status: Partial

Lean is **source-reviewed and uncompiled**. The initial duplicate-work audit covered 308 remote branches, 286 PR titles/descriptions and available question-path history, with no existing attempt at this identifier. A subsequent check of 30 newer PRs found no candidate identifier.

## Established in this draft

1. Literal five-flip CFN model, four parsimony probabilities and exact corner interpolation.
2. A minimal-sample failure of corner-only calibration, with exact maxima `1/12` and `5/64`, explicit attaining edge probabilities, and both wrong topologies handled.
3. Sharp one-site maximum-norm sensitivity `3`, its coordinate constants, and arbitrary-sample risk control.
4. Explicit nearest-grid rounding, uniformly valid scale repair, and a two-sided objective interval for every finite-grid optimum and every normalized nonnegative weighting.
5. Exact unrestricted minimax noncommitment `1 − 3α/2`, explaining why unweighted worst-case optimization cannot force useful data dependence.

These statements cover all sample sizes and all five branch probabilities in the closed CFN parameter box. The finite rational LP construction gives an additive epsilon solution of the specified randomized weighted-design problem. The full five-dimensional grid can be large; practical scalability is not claimed.

## Remaining scope

- Choosing a preferred weighting or separated alternative set requires a scientific design objective. There is no unique canonical choice asserted here.
- Exact deterministic-region optimization, globally optimal use of the eight complementary binary patterns, and larger taxon/state spaces are not solved.
- More general substitution processes, rate mixtures and dependence between sites are outside the model.
- Kernel replay and external scientific/novelty review are outstanding. The original 1978 full text and erratum were not accessible.

## Parked strengthening

A potential faster certification route uses interpolation curvature rather than first-order Lipschitz control. For a coordinate with one-site TV sensitivity `c_i`, the candidate second-derivative bound is `2N(N−1)c_i²`. Summing interpolation remainders over the five-dimensional grid suggests the alternative error budget `N(N−1)/(8m²)` because `sum c_i² = 2`. This has been mathematically sketched but is **not formalized, not a numbered result, and not used by the code or certificate**. Establishing all derivative/product and interpolation steps is a separate continuation.

## Throughput decision

The original iid model, the concrete calibration obstruction and the complete first-order design certificate are packaged now. Further refinements are parked rather than expanding this draft into a new statistical programme.
