# Exact nonlinear phylogenetic Hill rarefaction

**Question:** `nipperess2013.1` (2013). Compute the mean and variance of abundance-weighted phylogenetic Hill diversity under rarefaction, especially the nonlinear orders one and two.

**Result:** a tree convolution evaluates the nonlinear statistic itself over all uniformly sampled labelled subsets. It gives every real order-one moment in **O(V m²)** scalar operations on an ultrametric tree. A sparse integer generating function gives **exact order-two moments and variance on arbitrary rational-length rooted trees**, using each sample's own mean-depth normalization. Conditioning on total sampled path length extends all real order-one moments to arbitrary rational-length trees with pseudopolynomial real-arithmetic cost. No taxon-count bound is imposed.

**Status:** source-reviewed, uncompiled research draft. The mathematical arguments and paper–Lean correspondence were reviewed by the research agent and parent agent. The source contains no proof holes or custom axioms in the library or Solution. Lean elaboration, kernel checking, the enforcing axiom audit, and Palomar Comparator have **not** run. The manuscript and metadata use the same status.

## What is computed

For a sample of `m` observations, let `K_e` be its descendant count at edge `e`.

| Statistic | Exact algorithm | Scope and cost |
|---|---|---|
| Order one, `D̄₁ = exp(Σ ℓ_e/H h(K_e/m))` | Set the edge potential to `exp(r ℓ_e/H h(k/m))` and convolve child count rows. The root coefficient divided by `choose(N,m)` is `E[D̄₁^r]`. | Any real moment `r`; arbitrary real branch lengths on a clock tree; O(Vm²) real-arithmetic operations. The prototype is floating point, without certified rounding bounds. |
| Order one on any rooted tree | Condition on `A=ΣL_e K_e`, mark it with a polynomial, extract coefficient `A=a` with exponent normalized by `a`, and sum over `a`. | All real moments; positive observed root paths; pseudopolynomial real arithmetic, evaluated in floating point. |
| Order two on a clock tree | Store the integer score `Q=ΣL_e K_e²`, counting how many subsets attain it. Evaluate `(Hm²/Q)^r`. | Exact integer/rational arithmetic after rational-length scaling; sparse, output-sensitive and pseudopolynomial. |
| Order two on any rooted tree | Store `J=B A+Q`, where `A=ΣL_e K_e` and `B=1+m²ΣL_e`. Quotient and remainder recover both scores; evaluate `(mA/Q)^r`. | Arbitrary rational-length trees with positive root distance at every observed tip. Unequal tip depths, zero-length internal edges and empty leaves are allowed. |

Means and variances come from the first two raw moments. The formalization derives the recurrence from an explicit bijection on **actual labelled observation subsets**; it does not posit independence of descendant counts or assume the recurrence's correctness.

The two-tip counts `(2,1)` at rarefaction depth two give `D̄₁=D̄₂∈{1,2}`, mean `5/3`, and variance `2/9`. Transforming expected collision probability instead gives `3/2`. This distinguishes the requested expectation of the nonlinear statistic from a nonlinear transformation of expected entropy.

## Why this question

The original [Nipperess–Matsen paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC3699894/) explicitly singles out these nonlinear expectations and variances. The definitions and the nonclock mean-depth correction follow [Chao–Chiu–Jost (2010), §4](https://pmc.ncbi.nlm.nih.gov/articles/PMC2982003/). This question is independent of the existing BWPD rarefaction work for `mccoy2013.1`.

The generic convolution and sum-product principles are classical and credited in the paper. The contribution claimed in this draft is the direct nonlinear rarefaction computation and its stated guarantees. The [2017 Hsieh–Chao abstract](https://doi.org/10.1093/sysbio/syw073) and author PDF links were inspected; the full PDF could not be retrieved in this session. The catalogue's distinction between transformed expected entropy and expected sample Hill diversity is preserved. A comprehensive novelty review remains necessary before journal submission.

## Files and reproduction

- `docs/paper.pdf` and `docs/paper.tex`: manuscript with six numbered results, explicit proofs and scope.
- `checks/solver.py`: normalized floating order-one DP and exact rational order-two DPs; standard library only.
- `checks/verify.py`: independent exhaustive labelled-subset checks, numerical stability regression and a reproducible larger example.
- `lean/HillRarefaction/`: definitions, core proof draft and nonclock packed-score extension.
- `lean/palomar/HillRarefaction/`: independent Challenge/Solution, comparator configuration and schema-valid submission metadata.
- `lean/scripts/`: literal signature/definition checks, target mapping and a supplied enforcing axiom audit.

```sh
python checks/verify.py
python checks/solver.py checks/witness.json 2
python checks/solver.py checks/witness.json 2 --nonclock
python lean/scripts/check_package.py
```

Verification performed: **216** clock cases with six comparisons each; **341** additional clock/nonclock cases checking exact packed scores and three conditioned order-one moments; and an order-one overflow regression at `N=1200,m=600`. For 128 observations rarefied to 16 on a balanced 32-tip tree, there are **93,343,021,201,262,177,400** subsets. The order-one DP needs **2,390** count-pair products per moment; the clock order-two DP has **302** final score states and **233,230** sparse coefficient products. These are reproducible example counts, not a worst-case fast-runtime claim for the histogram algorithm.

## Palomar handoff

The submission project path is `nipperess2013.1-nonlinear-hill-rarefaction/lean`. It follows `fischer2025-perfect.3-fixing-taxon-extremum`: independent copied definitions, **40** literal-matched theorem targets, pinned Lean/Mathlib, metadata, Comparator configuration and audit. The library and Solution contain zero source proof holes; the Challenge intentionally contains one placeholder per target.

The package is prepared for validation/submission; it has not been submitted. The remaining formal validation commands are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HillRarefaction/comparator.json
```

The Comparator command requires the external Comparator executable and its sandbox prerequisites, as in the reference layout. The project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Remaining scope

Certified numerical error, arbitrary real nonclock lengths, coverage-based sampling, extrapolation, and empirical microbiome benchmarking remain open here. The exact histogram can have many states and costly rational output. The source-level complexity proof checks a conservative recurrence budget; it does not formalize a machine-level implementation or bit complexity.

The-Anh Vu-Le directed the work. OpenAI GPT-6 Astra Pro agents developed the proof draft, implementation and manuscript. No person has reviewed the proof line by line, and no source author was contacted. Apache-2.0, under the repository license.
