# Research status and selection

**Status:** **Claimed (solved)** for `qr-star.6`.

## Selected question

Catalogue ID: **`qr-star.6`**. Source: Yasamin Tabatabaee, Sebastien Roch and Tandy Warnow, *QR-STAR: A Polynomial-Time Statistically Consistent Method for Rooting Species Trees Under the Coalescent*, Journal of Computational Biology 30 (2023), 1146–1181, [DOI](https://doi.org/10.1089/cmb.2023.0185), §6, p.1167.

The authors ask for consistent costs beyond their linear combination of invariant, inequality and shape penalties. This directory supplies one explicit nonlinear alternative and its proof. It is not a characterization of all consistent objectives or an empirical accuracy study.

The target was selected after the repository's exact-ID and directory audit found no existing `qr-star.6` package. A parallel investigation of original QR inconsistency addresses a different question; this package does not claim that negative result. The connection is only motivation for handling equality-class refinements directly.

## Primary-source novelty audit

The audit was completed on 29 November 2026 (America/Chicago). It is a scoped search, not proof that no unpublished or unindexed related result exists.

| Source checked | Relevant established result | Consequence for this contribution |
| --- | --- | --- |
| [Allman–Degnan–Rhodes 2011](https://doi.org/10.1007/s00285-010-0355-7) | Rooted species-tree identifiability and the gene-topology probability classes/orders | Treat the stochastic table as published background; do not claim new MSC identifiability. |
| [Tabatabaee–Sarker–Warnow 2022](https://doi.org/10.1093/bioinformatics/btac224) | QR, linear quintet encoding and weighted discrepancy scoring | Credit the all-taxon pipeline and linear encodings. |
| [Tabatabaee–Roch–Warnow 2023](https://doi.org/10.1089/cmb.2023.0185), §§2–4,6 | Separate shape classifier; weighted invariant/order/shape penalties; consistency and branch-dependent sample bounds | The proposed maximum of positive-margin residuals is a different construction. The prior worst-case sample order is not improved here. |
| [Tabatabaee 2025 dissertation](https://www.ideals.illinois.edu/items/139482), Chapter 4, especially §4.6, pp.112–113 | Repeats the weighted-sum method and explicitly repeats the open direction of other cost forms | No positive-margin maximum objective was found in this primary-source follow-up. The entire cached PDF search had no match for “margin”; the full conclusion was inspected. |
| [Official QR-STAR implementation](https://github.com/ytabatabaee/QR-STAR) | Existing STAR/D cost options and rooted-shape step | No matching objective was found in the bounded implementation audit. |
| [Huber–Moulton–Steel 2017](https://doi.org/10.1007/s00285-017-1117-6) | Triplet covers based on choosing leaves in the three components at an internal vertex | Credit the vertex-witness construction as a direct application of standard graph ideas. |

Targeted searches included `"QR-STAR" "cost" "nonlinear"`, `"quintet rooting" "margin" score consistency`, `"QR-STAR" "cost functions" "linear"`, and `"phylogenetic" "quintet" "maximum" "margin" rooting`. They did not identify a previous proof of this objective.

## Established in this draft

- A positive-margin maximum score separates all 105 labeled rooted-quintet signatures, with 10,920 direct contradiction witnesses.
- Uniform deterministic bounds: true score at most $2e$, false score at least $\min(g,\tau)-2e$; therefore $4e<\tau\le g$ is sufficient.
- The maximum across any root-identifying family preserves this separation for every candidate root edge.
- The actual IID product experiment satisfies a finite error bound $30|Q|\exp(-2me^2)$, without independence between quintet coordinates.
- Every multiplier $c>4$ yields the explicit fixed-sample budget $c^2\log(30|Q|/\delta)/(2g^2)$.
- A vanishing confidence schedule gives statistical consistency. The default is $\delta_m=\delta/(m+1)^2$, not a fixed confidence level.
- A complete Newick CLI and a root-identifying family with $|Q|\le n-2$ instantiate the method on an arbitrary supplied binary tree.

## Scope boundaries and remaining work

The numbered theorems are the finite signature, deterministic, concentration and consistency statements in the paper. The graph construction and MSC interpretation are explicitly separated applications with full hand proofs/background references and executable cross-checks. Lean source has been reviewed but not compiled, so elaboration and kernel verification remain outstanding. The submission archive is prepared for review; no registry submission is claimed.

The scalar constant four is sufficient for this proof, not claimed globally optimal. The all-taxon gap estimate is inherited from QR-STAR and yields the same known worst-case short/long branch dependence. The implementation is deliberately transparent and slower than the optimized original QR traversal. Empirical benchmarking, optimized cost evaluation, statistical robustness to estimated gene trees, missing taxa, dependent loci and data-adaptive quintet selection are still open.

No extra problem was combined into this directory. The package is specific to `qr-star.6` and is intended for one PR.
