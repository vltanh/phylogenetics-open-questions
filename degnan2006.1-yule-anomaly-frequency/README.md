# Finite-rate Yule anomaly certificates

**Question:** `degnan2006.1` (Degnan–Rosenberg, 2006). **Status:** a quantitative partial answer for a specified stopped Yule model. **Lean:** complete source-reviewed proof drafts, deliberately uncompiled; no kernel-verification claim.

The package gives a sufficient anomaly test for an arbitrary number of taxa:

\[
\binom n2 H<\log\frac{M_n}{r(S)}.
\]

Here `H` is the time from the youngest species divergence to the root, `r(S)` is the species topology's number of labeled rankings, and `M_n` is the maximum such count. The proof compares full MSC path densities with the unrestricted Kingman process. It does not infer global anomaly from an anomalous induced quartet.

For a pure-birth Yule process started with two root lineages and stopped at `n` tips, shape and internal waiting times are independent. The test therefore gives an explicit lower bound on anomaly frequency at every finite speciation rate. The exact certificate mass can be computed from the ranking-count histogram. A cheaper **O(n²) integer-arithmetic dynamic program** computes maximum rankings and their Yule mean, then an integer Markov inequality gives a useful bound without a histogram or gene-tree enumeration. Exact rational logarithm/exponential enclosures make the implementation's lower bounds rigorous.

## Main bound

With pairwise coalescent rate one, let `λ` be the per-lineage Yule birth rate, `C = choose(n,2)`, and `μ_n` the mean ranking count. For any integer `1 ≤ K < M_n`,

\[
\Pr(\mathrm{AGT})\ge
\max\{0,1-(\mu_n-1)/K\}
\,(1-z)^{n-2}(1+(n-2)z),\qquad
z=(K/M_n)^{\lambda/C}.
\]

The maximum and second-moment tables satisfy

\[
M_n=\max_k\binom{n-2}{k-1}M_kM_{n-k},\quad
A_n=\sum_k\binom{n-2}{k-1}^{2}A_kA_{n-k},\quad
\mu_n=A_n/(n-1)!.
\]

The implementation returns a rational lower bound, with its displayed fraction rounded downward to 18 decimal places. The Python API retains the full exact `Fraction`. Example checked lower bounds are `0.8971963645` for `n=20, λ=1000` and `0.9999943545` for `n=100, λ=10000`. These are illustrative certificate bounds in the stated time scale, not estimates of exact frequency or biological rate calibration.

## Prior art and unresolved scope

[Kim, Rosenberg and Degnan (2020)](https://doi.org/10.1093/molbev/msz305) already studied anomaly frequencies under birth–death models and proved the high-rate lower bound obtained by excluding maximum-ranking species-tree shapes. Our full certificate mass tends to that known bound. The proposed advance is the **finite-rate density envelope and moment algorithm**, not that asymptotic observation. The original question's broad claim about realistic species trees remains unresolved.

The true anomaly probability is not computed exactly, and no monotonicity theorem for that true probability at all `n` is asserted. Birth–death, fixed-age and incomplete-sampling conventions are outside this package. A sufficient test may miss many anomalous trees.

## Files and reproduction

- [Draft paper](docs/paper.tex), with every numbered result matched to Lean, and the [hand stochastic interpretation](EXTENSIONS.md).
- [Lean source](lean/YuleAnomaly/Main.lean), [independent Challenge](lean/palomar/YuleAnomaly/Challenge.lean), [Solution](lean/palomar/YuleAnomaly/Solution.lean), [comparator configuration](lean/palomar/YuleAnomaly/comparator.json), and [v0.4 metadata](lean/palomar/YuleAnomaly/formalization.yaml).
- [Exact bound algorithm](checks/bounds.py), [independent verifier](checks/verify.py), and [recorded results](checks/results.json).
- [Source review](SOURCE_REVIEW.md), including deferred verification.

Run from this directory:

```sh
python3 checks/verify.py
python3 checks/bounds.py 20 1000 --refined --grid 16 --log-steps 8 --exp-steps 32
python3 checks/bounds.py 8 100 --histogram
python3 lean/scripts/check_package.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The exact verifier passed 850 unordered species shapes through 12 taxa, 18 MSC instances with 6,390 rational topology probabilities, three positive height certificates, and 28 Bernoulli CDF identities. Thirty-six high-precision decimal checks of rational analytic enclosures are diagnostics only. A separate exact forest recursion is reused with attribution from `than2011.1-mdc-anomaly-certificates/checks/coalescent.py` in this repository.

## Formalization boundary

Lean proves the finite rate-budget algebra, implication from density bounds to anomaly, ranking-list normalization and both dynamic-program recurrences, integer weighted moment inequality, CDF identity/monotonicity, and rational enclosures. The paper proves the MSC path-space identification/integration, the star-history interpretation, and the Yule/order-statistic and species-shape distribution bridges in ordinary mathematics. They are not secretly assumed as new Lean axioms, nor claimed kernel-verified.

The pinned toolchain is Lean/Mathlib `v4.37.0-rc1`, with exact transitive revisions in the copied lockfile. Solution sources contain no placeholders; only the independent Palomar Challenge has its conventional statement placeholders. Compilation, axiom auditing, and comparator execution remain deferred at the user's request. The package is ready for those checks and a subsequent Palomar submission; it has not been submitted.
