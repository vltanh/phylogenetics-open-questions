# Exact rarefaction and unbiasedness of balance-weighted phylogenetic diversity

> **Verification passed.** The proof library, Challenge, and Solution compile; the enforcing axiom audit and numerical/alignment checks pass; and the sandboxed comparator validates all 12 targets with both Lean's kernel and NanoDa. [Successful CI run](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271054693).

Question [`mccoy2013.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), from McCoy and Matsen (2013), asks for the expectation of BWPDθ under rarefaction.

## Result and scope

**Sharp θ = 1 criterion.** For every finite tree with nonnegative edge lengths, rarefaction to depth `m` preserves the full sample's expected BWPD1 exactly when every positive-length edge has at most `m/2` reads on its smaller side. Equivalently, `m ≥ 2 min(a_e, N−a_e)` for every such edge. Below this threshold the bias is strictly downward. Zero-length edges impose no restriction.

For a population of `N` labelled individual reads, a uniformly sampled `m`-subset, and a tree edge with `a` reads on one side, the exact expected edge score is

`sum_k choose(a,k) choose(N-a,m-k) f(k) / choose(N,m)`.

The Lean proof **derives** the hypergeometric count from the bijection
`S ↦ (S ∩ A, S \ A)` on actual sampled subsets. It then sums over arbitrary edge scores. Substituting the balance-power score gives an explicitly computable answer for every real exponent, including the occupied-edge convention at θ = 0. No binary-tree, molecular-clock, or fixed population-size assumption is used.

The finite sum is classical probability specialized to the authors' statistic, not a new general probability law or a constant-length formula for fractional moments. It removes Monte Carlo sampling error in conditional rarefaction evaluation. A claim of publishable novelty requires independent review.

The additional finite-population results derive unbiased sample averages, Jensen downward bias for concave scores, and monotonicity in sampling depth. They allow arbitrary fixed fractional read values in `[0,1]`; rarefaction resamples the reads, without an additional random placement draw. The continuous balance power is concave for `0 ≤ θ ≤ 1`; at θ = 0 its ordinary real-power convention differs from the occupied-edge convention, as the paper explains.

A balanced population of four reads, sampled to depth three, has zero θ = 0 bias but θ = 1 bias `1/3`. Therefore increasing θ does not universally reduce absolute rarefaction bias. This does not contradict the original empirical observations.

## Files

- [`docs/paper.pdf`](docs/paper.pdf): coherent draft with motivation, sources, exact statements and proofs.
- [`docs/paper.tex`](docs/paper.tex): manuscript source.
- [`lean/Rarefaction/Defs.lean`](lean/Rarefaction/Defs.lean): actual finite-sample model and BWPD definition.
- [`lean/Rarefaction/Main.lean`](lean/Rarefaction/Main.lean): the sampling-to-hypergeometric counting bridge.
- [`lean/Rarefaction/Mean.lean`](lean/Rarefaction/Mean.lean): arbitrary-score transform, BWPD specialization, endpoint and complement properties, exact counterexample.
- [`lean/Rarefaction/Bias.lean`](lean/Rarefaction/Bias.lean): unbiased averaging, Jensen, balance-power concavity.
- [`lean/Rarefaction/Depth.lean`](lean/Rarefaction/Depth.lean): nested subsampling and monotonicity in sampling depth.
- [`lean/Rarefaction/BalanceOne.lean`](lean/Rarefaction/BalanceOne.lean): sharp single-cut and whole-tree unbiasedness criteria.
- [`checks/verify.py`](checks/verify.py): reusable exact evaluator and independent enumeration.
- [`checks/verify_threshold.py`](checks/verify_threshold.py): direct exact-subset checks of the sharp θ = 1 threshold.
- [`lean/palomar/Rarefaction/`](lean/palomar/Rarefaction/): Challenge, Solution, comparator configuration, submission metadata.

## Reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/Rarefaction/comparator.json
cd ..
python3 checks/verify.py
python3 checks/verify_threshold.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The comparator requires a host supporting bubblewrap and a compatible `nanoda_bin` on `PATH`. The [CI workflow](https://github.com/vltanh/phylogenetics-open-questions/blob/2b251263fd852bebe337fac1150d232635b4c5f3/.github/workflows/placement-theory.yml) supplies reproducible setup, pinning NanoDa to `8de7e0c4ed3052745a7f8725164efd9e76d84c56`, the revision selected by the Lean toolchain. The only `sorry` declarations are the unanswered Challenge targets; the Solution imports the proved library rather than the Challenge. No submission to Palomar has been made.

The audit checked all 90 declarations from the proof-library and Solution modules and fails if any depends on an axiom other than `propext`, `Classical.choice`, or `Quot.sound`. It also requires all principal manuscript results to be present. The independent Challenge's deliberate holes are excluded from the proof dependency graph.

The Python evaluator accepts nonnegative exponents. Its checks cover `N ≤ 9`, every depth and split abundance, five exponents, and overlapping splits: 3,324 checks pass. Probabilities and θ = 0/1 values use exact rational arithmetic; other powers use floating point. For `N=8, m=4`, splits of sizes `3,4`, lengths `3/2,2/3`, and θ = 1, the exact mean is `1271/840`.

A separate direct-subset computation checks all 235 combinations of `1 ≤ N ≤ 10`, smaller-side abundance, and positive rarefaction depth. It confirms the exponent-one unbiasedness threshold and strict downward bias below it using exact rational arithmetic.

## Limits and remaining work

The expectation formula uses definite individual-to-tree assignments. A fractional placement distribution does not produce a binary hypergeometric count; Jensen's theorem covers its bias but the fast binary-count transform does not. Compact fractional-moment formulas, variance, sample-size error bounds, extrapolation to unseen species, and empirical improvements in biological inference remain outside this package.

Sources: [McCoy and Matsen 2013](https://doi.org/10.7717/peerj.157), [Nipperess and Matsen 2013](https://doi.org/10.1111/2041-210X.12042), [Hsieh and Chao 2017](https://doi.org/10.1093/sysbio/syw073). Search checked November 29, 2026; no exhaustive novelty guarantee is claimed. The project and paper were generated by OpenAI Codex at the maintainer's request and have not received human mathematical review.
