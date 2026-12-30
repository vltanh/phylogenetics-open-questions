# Lean scope

[Core.lean](lean/CriticalCensus/Core.lean) defines the finite count recursion and the analytic quantities used in the manuscript. [Solution.lean](lean/palomar/CriticalCensus/Solution.lean) proves nonnegativity and normalization of the finite count law for any row-stochastic channel. It proves that census total variation for the transient-to-absorbing channel equals the binomial branching survival probability, with a positive lower bound at every depth in the supercritical transient regime. At retention $1/\sqrt b$, Lean proves the critical equality and positive distance for every integer $b\ge2$. At $b=4$ and retention $1/2$, it gives the explicit lower bound $3/4$. The total variation converges to a positive limit in the supercritical transient regime.

The general irreducible Gaussian profile and sharp rate, common support and Fourier bounds, conditional local approximation, and covariance Gramian estimates are results of the [manuscript](docs/paper.pdf). The [proof map](docs/paper_routes.tsv) identifies their scope.

From `lean/`, run the pinned toolchain.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/CriticalCensus/comparator.json
```

The standalone source archive contains the manuscript, pinned Lean dependency manifest and replay scripts. Verify its extracted manifest with `sha256sum -c SHA256SUMS`. Run `python3 checks/verify.py` and `python3 checks/independent.py` from the package root.
