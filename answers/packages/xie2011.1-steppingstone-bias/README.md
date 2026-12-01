# When a finite steppingstone ladder cannot control logarithmic bias

**Question:** `xie2011.1`. Xie et al. connect log-scale bias with Monte Carlo variance and ask how many stepping stones are sufficient as data sets grow in size and complexity. [Xie et al. (2011), Discussion, p. 158](https://pmc.ncbi.nlm.nih.gov/articles/PMC3038348/)

**Status:** a partial theoretical answer. The pinned Lean build, kernel axiom audit, and default-kernel Comparator passed all 16 targets. NanoDa was unavailable locally.

## Results

Let the likelihood satisfy `0 < L ≤ C < ∞` almost surely, write `Y = −log(L/C)`, and use independent exact power-posterior draws within each rung. Sample sizes and the number of rungs are finite and positive.

1. **Exact prior-tail criterion.** If the first rung uses `M` draws, its expected negative log sample mean is finite exactly when

   \[
   \int_0^\infty \Pr(Y>u)^M\,du<\infty.
   \]

   This criterion is independent of the positive first temperature increment. Every subsequent positive-temperature rung has finite expected log cost. The finite whole ladder therefore has finite expected cost exactly when its first rung does. The log bias differs from this cost by a finite log normalizer.

2. **A quantitative obstruction for every finite budget.** For prior masses `1/2, 1/2` and normalized likelihoods `exp(−R), 1`, the downward log bias satisfies

   \[
   B\ge 2^{-M_1}\delta_1R-\log 2.
   \]

   Thus every fixed finite ladder and finite set of sample sizes has unbounded bias over this family. For each individual member, the bias is finite. The argument concerns the logarithm; it does not contradict unbiasedness of the raw evidence estimator under independent unbiased rung estimates.

3. **An explicit positive phylogenetic realization.** A one-character CFN quartet with all five edges sharing a parameter `0 < t ≤ 1/4` has likelihood

   \[
   L(t)=\frac{1-(1-2t)^4}{16},\qquad L(1/4)=15/256.
   \]

   The inverse `t(z) = (1 − √√(1 − 15z/16))/2` realizes every ratio `z ∈ (0,1]`. Equal prior masses at `t(exp(−R))` and `1/4` realize the finite model exactly. Taxon count, topology, alphabet, sequence length, parameter count, and prior masses remain fixed; only one support location varies.

The obstruction fixes the ladder and all sample sizes before choosing the prior. It leaves model-dependent schedules, fixed standard priors, correlated MCMC samples, and control of Monte Carlo variance open. The counterexample uses two atoms on a tied-edge model. The tail theorem assumes a strictly positive likelihood almost surely.

## Contents

| Path | Purpose |
| --- | --- |
| `docs/paper.tex` | Complete manuscript with seven numbered results, proofs, references, and scope notes |
| `lean/Steppingstone/Defs.lean` | Probability, finite-sampling, and CFN model definitions |
| `lean/Steppingstone/Tail.lean` | Product-measure tail identity and actual normalized exponential-tilt proofs |
| `lean/Steppingstone/Finite.lean` | Complete finite iid expectation, Jensen gaps, telescoping, and budget obstruction |
| `lean/Steppingstone/Quartet.lean` | Internal-state likelihood sum, explicit inverse, and quartet obstruction |
| `lean/Steppingstone/Main.lean` | Proof-library entry point |
| `lean/palomar/Steppingstone/` | Independent Challenge, Solution, Comparator configuration, and metadata |
| `lean/scripts/sync_challenge_defs.py` | Generates and checks shared definitions and exact target statement interfaces |
| `lean/scripts/Audit.lean` | Kernel axiom audit for all Solution targets |
| `checks/verify.py` | Independent deterministic finite checks using rational and high-precision arithmetic |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Lean and Mathlib are pinned to `v4.37.0-rc1`, with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and the reference project's dependency manifest.

## Paper–Lean correspondence

All seven numbered manuscript results have matching proof declarations. The Palomar interface exports 16 targets, copied verbatim from the proof-library theorem headers. The sample-size convention in Lean is `M = m + 1`. The general-measure whole-ladder theorem concerns the sum of extended expected nonnegative log costs; the manuscript interprets this as bias by adding the finite log normalizer. The finite-model telescoping identity is itself formalized.

The Challenge imports only Mathlib and contains independent copies of the shared definitions; its deliberate `sorry` placeholders are the submission problems. The proof library and Solution contain no admissions, custom axioms, or `native_decide`. The kernel audit found only the standard axioms `propext`, `Quot.sound`, and `Classical.choice` across all library and Solution targets.

## Verification performed

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
```

The deterministic computation passed 198 exact CFN root sums, 15 exact discrete tail identities, 2,364 sample log bounds, 125 finite-ladder checks, and 110 inverse-quartet checks. These test the constructions independently of the Lean code; they do not replace the uniform proofs. The synchronization check verifies all 16 target interfaces and shared definitions and scans proof sources for forbidden proof tokens.

The manuscript and formal statements received an independent agent review, including checks of the pinned Mathlib APIs for product measures, layer-cake integration, tilted-law integrability, finite minima, and square-root inequalities. No human line-by-line review or source-author endorsement is claimed.

## Prior work and research record

The question had no prior question-specific result in the repository's reviewed PR ledger at selection time. The focused literature check covered these primary sources:

- [Xie et al. (2011)](https://doi.org/10.1093/sysbio/syq085), which introduces steppingstone sampling and expressly poses the logarithmic-bias/ladder-size question; [accessible full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3038348/).
- [Friel, Hurn, and Wyse (2014)](https://doi.org/10.1007/s11222-013-9397-1), [preprint](https://arxiv.org/abs/1209.3198), which derives adaptive placement for power-posterior quadrature and applies the schedule empirically to steppingstone bias in Section 5.
- Chatterjee and Diaconis establish general importance-sampling sample-complexity obstructions in terms of relative entropy. [Chatterjee and Diaconis (2018)](https://doi.org/10.1214/17-AAP1326)
- Maddison et al. relate the bias of logged Monte Carlo estimates to their variance asymptotically under inverse-moment and higher-moment assumptions. [Filtering Variational Objectives, Proposition 1(c)](https://arxiv.org/abs/1705.09279)

Jensen's inequality, the layer-cake identity, and the general existence of importance-sampling difficulties are established facts. The proposed contribution is the exact steppingstone prior-tail criterion combined with the quantitative finite-budget obstruction and its explicit strictly positive CFN realization. This focused check did not locate that combination; exhaustive novelty is not asserted.

A tractable continuous-prior extension was considered: pull back a Beta law through the normalized quartet likelihood, obtaining explicit one-draw-per-rung bias and a shifted geometric ladder. That extension was parked because optimal annealing schedules have substantial prior literature and its continuum probability bridge would require additional formal work. It is not included among this package's established or formalized results. Useful next work is quantitative upper bounds under specified conventional branch priors, followed by a dependent-sample analogue of the first-rung tail condition.

## Attribution

The-Anh Vu-Le directed the research and packaging. OpenAI Codex agents developed the arguments, drafted the paper and proof sources, and performed the checks. Lean 4 and Mathlib supply the formal foundations. This is a source-reviewed research draft.

## Submission bundle

[Review record and submission fields](docs/SUBMISSION.md) · [Portable source archive](submission/xie2011.1-steppingstone-bias-palomar.tar.gz) · [Archive checksum](submission/SHA256SUMS).
