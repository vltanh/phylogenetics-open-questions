# Exact rarefaction moments and unbiasedness of balance-weighted phylogenetic diversity

> **Verification status.** The original 12 targets were checked by Lean and NanoDa in the [predecessor CI run](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271054693). Their six source modules are unchanged. This extension adds 10 source-reviewed proof drafts for covariance, variance and a reusable tail transform. The additions have not been compiled or kernel-checked. All original numerical checks and 3,180 new checks pass; the expanded 22-target Challenge/Solution synchronization passes.

Question [`mccoy2013.1`](../../../../questions.tsv), from McCoy and Matsen (2013), asks for the expectation of BWPDθ under rarefaction.

## Result and scope

**Sharp θ = 1 criterion.** For every finite tree with nonnegative edge lengths, rarefaction to depth `m` preserves the full sample's expected BWPD1 exactly when every positive-length edge has at most `m/2` reads on its smaller side. Equivalently, `m ≥ 2 min(a_e, N−a_e)` for every such edge. Below this threshold the bias is strictly downward. Zero-length edges impose no restriction.

For a population of `N` labelled individual reads, a uniformly sampled `m`-subset, and a tree edge with `a` reads on one side, the exact expected edge score is

`sum_k choose(a,k) choose(N-a,m-k) f(k) / choose(N,m)`.

The Lean proof **derives** the hypergeometric count from the bijection
`S ↦ (S ∩ A, S \ A)` on actual sampled subsets. It then sums over arbitrary edge scores. Substituting the balance-power score gives an explicitly computable answer for every real exponent, including the occupied-edge convention at θ = 0. No binary-tree, molecular-clock, or fixed population-size assumption is used.

The finite sum is classical probability specialized to the authors' statistic, not a new general probability law or a constant-length formula for fractional moments. It removes Monte Carlo sampling error in conditional rarefaction evaluation. A claim of publishable novelty requires independent review.

The additional finite-population results derive unbiased sample averages, Jensen downward bias for concave scores, and monotonicity in sampling depth. They allow arbitrary fixed fractional read values in `[0,1]`; rarefaction resamples the reads, without an additional random placement draw. The continuous balance power is concave for `0 ≤ θ ≤ 1`; at θ = 0 its ordinary real-power convention differs from the occupied-edge convention, as the paper explains.

A balanced population of four reads, sampled to depth three, has zero θ = 0 bias but θ = 1 bias `1/3`. Therefore increasing θ does not universally reduce absolute rarefaction bias. This does not contradict the original empirical observations.

## New extension: exact variance and reusable tails

This package extends the existing work in [PR #7](https://github.com/vltanh/phylogenetics-open-questions/pull/7). Its new result computes **every covariance and the full variance of any edge-additive count score** on a rooted-tree split family. It applies to BWPD at arbitrary exponents, with no fixed number of taxa, reads, edges or branching degrees.

For two rooted-tree sides, either one contains the other or they are disjoint. They therefore partition the observed reads into three cells. If the cell sizes are `a,b,c`, the joint count probability is

`choose(a,i) choose(b,j) choose(c,m-i-j) / choose(a+b+c,m)`.

The proof derives this probability from a bijection on actual sampled subsets. Nested sides use the score product `f(i) g(i+j)`; disjoint sides use `f(i) g(j)`. The theorem `variance_diversity` combines those formulas into the complete double covariance sum. It assumes laminarity of the supplied descendant sets, which is the exact tree representation used by the paper and algorithm. It assumes no edge independence.

The mean uses at most `m+1` entries per edge and each joint table at most `(m+1)^2` entries. Thus direct table evaluation uses `O(E m)` mean terms and `O(E² m²)` variance terms after cell counts are known. These are scalar-operation counts; set-processing and arbitrary-precision integer costs are separate. The Python prototype streams joint-table rows and accepts taxon counts without expanding all reads.

A second result precomputes the tails of `min(K,m−K)`. For any balance score `h` with `h(0)=0`, its mean is the sum of successive differences `h(r+1)−h(r)` times those tails. All exponents reuse the same table. This is an application of the classical tail-sum identity, not a new general probability identity.

```sh
python3 algorithm/rarefaction.py algorithm/example.json --variance
```

The six-read, four-taxon example at depth three and exponent one returns exact mean `8/3` and variance `4/9`. All nonnegative integer exponents use exact rational arithmetic; noninteger powers use floating point. The prototype's tables and tree moments are compared with independent exhaustive subset enumeration.

## Files

- [`docs/paper.pdf`](docs/paper.pdf): coherent draft with motivation, sources, exact statements and proofs.
- [`docs/paper.tex`](docs/paper.tex): manuscript source.
- [`lean/Rarefaction/Defs.lean`](lean/Rarefaction/Defs.lean): actual finite-sample model and BWPD definition.
- [`lean/Rarefaction/Main.lean`](lean/Rarefaction/Main.lean): the sampling-to-hypergeometric counting bridge.
- [`lean/Rarefaction/Mean.lean`](lean/Rarefaction/Mean.lean): arbitrary-score transform, BWPD specialization, endpoint and complement properties, exact counterexample.
- [`lean/Rarefaction/Bias.lean`](lean/Rarefaction/Bias.lean): unbiased averaging, Jensen, balance-power concavity.
- [`lean/Rarefaction/Depth.lean`](lean/Rarefaction/Depth.lean): nested subsampling and monotonicity in sampling depth.
- [`lean/Rarefaction/BalanceOne.lean`](lean/Rarefaction/BalanceOne.lean): sharp single-cut and whole-tree unbiasedness criteria.
- [`lean/Rarefaction/CovarianceDefs.lean`](lean/Rarefaction/CovarianceDefs.lean), [`CovarianceCounting.lean`](lean/Rarefaction/CovarianceCounting.lean), [`Covariance.lean`](lean/Rarefaction/Covariance.lean): three-cell subset bijection, joint tables and complete variance proof drafts.
- [`lean/Rarefaction/Tail.lean`](lean/Rarefaction/Tail.lean): balance-tail identity and the endpoint bridge.
- [`algorithm/rarefaction.py`](algorithm/rarefaction.py): deterministic mean/variance evaluator and reusable tails.
- [`checks/verify_covariance.py`](checks/verify_covariance.py): 3,180 independent checks of the new probability tables, means and variances.
- [`checks/audit_extension.py`](checks/audit_extension.py): preserved-source hashes, proof-hole scan and package synchronization.
- [`checks/verify.py`](checks/verify.py): original reusable exact evaluator and independent enumeration.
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
python3 checks/verify_covariance.py
python3 checks/audit_extension.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The comparator requires a host supporting bubblewrap and a compatible `nanoda_bin` on `PATH`. The [CI workflow](../../../../.github/workflows/placement-theory.yml) supplies reproducible setup, pinning NanoDa to `8de7e0c4ed3052745a7f8725164efd9e76d84c56`, the revision selected by the Lean toolchain. The only `sorry` declarations are the unanswered Challenge targets; the Solution imports the proved library rather than the Challenge. No submission to Palomar has been made.

The predecessor audit checked all 90 declarations then present in the proof-library and Solution modules. The expanded audit has not been run. It is configured to fail if any declaration depends on an axiom other than `propext`, `Classical.choice`, or `Quot.sound`. It also requires all principal manuscript results to be present. The independent Challenge's deliberate holes are excluded from the proof dependency graph.

The Python evaluator accepts nonnegative exponents. Its checks cover `N ≤ 9`, every depth and split abundance, five exponents, and overlapping splits: 3,324 checks pass. Probabilities and θ = 0/1 values use exact rational arithmetic; other powers use floating point. For `N=8, m=4`, splits of sizes `3,4`, lengths `3/2,2/3`, and θ = 1, the exact mean is `1271/840`.

A separate direct-subset computation checks all 235 combinations of `1 ≤ N ≤ 10`, smaller-side abundance, and positive rarefaction depth. It confirms the exponent-one unbiasedness threshold and strict downward bias below it using exact rational arithmetic.

## Limits and remaining work

The expectation formula uses definite individual-to-tree assignments. A fractional placement distribution does not produce a binary hypergeometric count; Jensen's theorem covers its bias but the fast binary-count transform does not. The new three-cell formulas cover variance for definite assignments and laminar split families. Compact fractional-moment formulas, sample-size error bounds, faster large-tree covariance aggregation, extrapolation to unseen species, and empirical improvements in biological inference remain open here. The extended proof terms still require elaboration, dependency audit, and comparator verification before any new kernel-verification claim.

Sources: [McCoy and Matsen 2013](https://doi.org/10.7717/peerj.157), [Nipperess and Matsen 2013](https://doi.org/10.1111/2041-210X.12042), [Hsieh and Chao 2017](https://doi.org/10.1093/sysbio/syw073). Search checked November 29, 2026; no exhaustive novelty guarantee is claimed. The project and paper were generated by OpenAI Codex at the maintainer's request and have not received human mathematical review.
