# Prior-work audit for didier2011.1

Audit date: 2026-11-29 (client date). Baseline repository main: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection and repository exclusion

The parent investigation inventoried all 107 theoretical rows in the requested family, fetched 309 repository refs, and collected 286 pull requests, including closed work, into a session audit. This question was searched across the complete fetched refs/history and PR titles/bodies, not just the main working tree. Searches used the catalogue identifier `didier2011.1`, author/year variants, the paper title, and combinations of `unknown`, `threshold`, `parametric` and `parsimony`. No prior attempted solution directory, commit, or PR for this question was found. Matches to the original catalogue question and bibliography were not counted as approaches. No other question directory or shared catalogue has been edited by this package.

The question selected is the 2011 Section 4.4 complexity question, p.1496, asking whether the quadratic threshold algorithm can be analyzed in the number of unknown vertices instead of total tree size. Older age, a precise algorithmic target, and a separable known-state preprocessing step made this a tractable candidate.

The audit is a record of available repository history and indexed literature, not a guarantee that unindexed work does not exist. No prior approach was hidden or overwritten.

## Primary literature examined

1. **Gilles Didier (2011), Parametric Maximum Parsimonious Reconstruction on Trees**, Bulletin of Mathematical Biology 73, 1477–1502. DOI: https://doi.org/10.1007/s11538-010-9574-8; primary record https://pubmed.ncbi.nlm.nih.gov/20737226/. Original-paper indexed passages were read for the general known/unknown-node model, the state-threshold theorem, dynamic programming, and Section 4.4's complexity analysis and question. Direct full-file retrieval from the author's old site and CiteSeer mirror failed; this access limitation is recorded rather than claiming a complete line-by-line PDF reading. The relevant original passages were available through the search index.
2. **Vladimir Kolmogorov, Thomas Pock and Michal Rolinek (2016), Total Variation on a Tree**, SIAM Journal on Imaging Sciences 9(2), 605–636. DOI: https://doi.org/10.1137/15M1010257; complete author preprint https://arxiv.org/abs/1502.07770 (v3), https://arxiv.org/pdf/1502.07770; author page https://pub.ista.ac.at/~vnk/papers/TV_TREE.html. The full preprint was inspected. Sections 2 and 4 contain the generic clipped-message algorithm used here. Section 4.2 explicitly gives the O(n log n) piecewise-quadratic tree algorithm, and Section 4.3 Theorem 1 states the binary parametric threshold reduction credited to Hochbaum. **This is directly relevant published prior art, not just an analogy.** The message recurrence in our paper specializes their recurrence.
3. **Gilles Didier (2017), Time-Dependent-Asymmetric-Linear-Parsimonious Ancestral State Reconstruction**, DOI: https://doi.org/10.1007/s11538-017-0332-z; https://pubmed.ncbi.nlm.nih.gov/28819749/. The primary abstract and metadata were inspected. It develops a time-dependent quantitative generalization and polynomial algorithms. The full article was not exhaustively checked; no negative priority claim is based on it.

Representative search families included the exact original title with `complexity`, `unknown nodes`, and `threshold`; the DOI and citing follow-up titles; `parametric parsimony unknown nodes complexity`; and tree total-variation, parametric cuts and asymmetric binary reconstruction. Bibliographies and cited generic optimization directions led to KPR, which materially changed the novelty assessment.

## Novelty conclusion and answer to the catalogue

**The generic optimization is substantially answered in published literature.** This must be stated in the PR. We do not claim new invention of clipped messages, monotonic parametric binary optimization, or the O(n log n) quadratic tree-TV algorithm.

The package gives a complete handwritten O(N + m²) specialization to the original unit-edge binary parsimony model with arbitrary internal observations, exact known-node compression, all-node marginal intervals, unknown pendant lifting, and no degree restrictions. We did not find this exact phylogenetic unknown-node statement in the inspected sources. The result is therefore presented as a **Claimed explicit specialization / literature-based resolution**, with limited novelty, not as an entirely untouched open optimization problem solved from scratch.

Generic 2016 machinery suggests a stronger O(N + m log m) bound after suppression of zero-divergence unary paths. The required all-marginal lifting is checkpointed but not completed in that faster implementation/formal package. The present algorithm retains unary vertices, directly returns both thresholds, and is independently checkable.

## Review, corrections and limitations

Independent agents reviewed the energy reduction, endpoint behavior, recursive dynamic program and knot induction. They also independently brute-forced the solver on 168 additional trees and 923 exact λ probes. Review caught and corrected a superlinear constructor validation (`sorted(set(...))` replaced by a linear strict-order check), the work-bound coefficient (26 instead of 24), a Mathlib continuity API spelling, and fragile proof steps in availability and positive scaling.

The exact source-review boundary is in README.md and the paper: finite-input compression and recursive-tree optimization are formalized separately; graph-to-CoreTree construction, nonnegative-slope derivation from original input hypotheses, repeated deletion/reroot traversal bookkeeping, rational endpoint scan, and Python runtime refinement remain handwritten. No Lean elaboration, kernel verification, Comparator check or axiom-closure run occurred. The independent Challenge contains intentional target holes; Solution and proof modules contain none.
