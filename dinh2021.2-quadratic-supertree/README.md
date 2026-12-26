# Quadratic information and effective-sample rates for exponential-error supertrees

**Question:** `dinh2021.2` · **Result status: Partial** · **Lean status: source-reviewed draft, uncompiled.**

Dinh and Ho asked for a sharper convergence rate of maximum-likelihood supertrees. This package proves a quadratic local information bound for their normalized exponential metric-error model at a resolved interior truth, then obtains the rate

\[
d(\widehat T_k,T_*)=O_{\mathbb P}\!\left(\sqrt{\frac{\log k}{m_k}}\right),
\qquad
m_k=\min_{Q\in\binom X4}\#\{i\le k:Q\subseteq L_i\}.
\]

The estimator searches the entire compact BHV parameter space, including other topologies. If every quartet occurs in at least order `k^γ` loci, **any `γ > 0` suffices**. The original bound required `γ > 1/2` and had geometric power `4 max |L_i| − 4`. A missing-pendant-taxon experiment shows that the effective-sample power `m_k^(-1/2)` is optimal up to the logarithm. The finite-data bound also permits an additive likelihood optimization tolerance.

## Precise scope

Fix arbitrary finite `n ≥ 4`, unrooted BHV trees with pendant lengths, bounded parameter edges, and a binary true tree with every branch positive. Input masks have at least four taxa. Each leaf set has one fixed positive inverse scale `β_L`. Observation caps contain every candidate restriction and leave the restricted truth inside its maximal orthant and cap. The observation measure has full support, as for the usual union of capped full BHV orthants. This matters because restricting a tree can add edge lengths, and global identifiability uses full support.

The local result is `c d² ≤ H² ≤ KL ≤ C d²`. Its proof uses two fixed observation balls, so the normalizing constant may depend on the candidate tree. The all-topology likelihood argument uses a finite cover and actual independent product laws. No projective consistency across leaf-set distributions is assumed.

**Still open:** singular or observation-boundary truths; other identifiable error families from the source's broader framework; removal of the logarithm; constants uniform as taxon count grows; an efficient algorithm for global likelihood optimization.

## Contents

| Item | Location |
|---|---|
| Draft paper | [PDF](docs/paper.pdf), [LaTeX](docs/paper.tex) |
| Repository and primary-literature audit | [sources.md](docs/sources.md) |
| Exact paper/source correspondence and review | [ALIGNMENT.md](docs/ALIGNMENT.md) |
| Lean proof modules | [lean/SupertreeRate](lean/SupertreeRate) |
| Independent Challenge/Solution, metadata, Comparator | [lean/palomar/SupertreeRate](lean/palomar/SupertreeRate) |
| Submission instructions and remaining validation | [SUBMISSION.md](docs/SUBMISSION.md) |
| Reproducible submission archive | [submission.zip](submission.zip), [SHA-256](submission.sha256), [manifest](manifest.json) |
| Independent numerical/exact checks | [verify.py](checks/verify.py), [results](checks/verification.json) |

## Verification and formal boundary

The draft proves the cap inequalities and positive cap volume, the actual measure-space information bound, normalization/log-density identities, the product-law affinity estimate, the finite-net probability bound, coverage arithmetic, and two-point testing inequality. The measurable orthant chart and its Euclidean distance/volume identities are explicit structural inputs.

The paper's BHV specialization uses cited background: the quotient tree-space construction, weighted-quartet identification and local separation, compact covers, and classical Pinsker/KL additivity. These facts and the interpretation of deleting a pendant taxon are not rebuilt in Lean. Thus this is a **generic formal core with a documented tree-space application**, not an end-to-end kernel-checked theorem about a graph-based BHV implementation.

Static review finds no proof admissions or custom axioms in the proof modules or Solution. The independent Challenge has 25 intentional holes. A separate agent reviewed the mathematics and high-risk Mathlib API uses. **No Lean compilation, evaluated axiom audit, Comparator, NanoDa, independent human review, or external Palomar submission has occurred.**

Independent checks passed: 1,000 exact-rational cap cases, 2,403 scalar cases, 90 continuous three-ray exponential models, 72 exact finite-model MLE event bounds, and 20 product-affinity identities. These support the argument; they do not replace a continuous proof or kernel verification.

## Reproduce without compiling Lean

Use Python 3.10 or newer. The mathematical checker uses only the standard library. Metadata validation additionally uses `PyYAML` and `jsonschema`.

```bash
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit.py
python checks/package.py
```

The metadata audit reports explicitly if its optional Python dependencies are absent. The supplied report was generated with both installed. The project pins Lean/Mathlib `v4.37.0-rc1`, matching the requested Fischer reference layout. Future kernel-validation commands are in the submission note.

## Prior work and attribution

The repository audit covered fetched branch/history paths and the 286-PR inventory available before this work; the exact question had no previous attempt found. Related repository MRP-threshold and Bayesian-amalgamation results were inspected and excluded from the scope. The primary-literature search found the original slower rate and relevant geometric/statistical tools, but no prior proof of this exact effective-coverage statement. Publication priority remains subject to specialist review; the package does not claim that a negative search proves novelty.

Research was directed by The-Anh Vu-Le. OpenAI Codex agents developed the mathematical draft, Lean source, checks, and packaging. Source authors have not been contacted. The repository's Apache-2.0 license is included.
