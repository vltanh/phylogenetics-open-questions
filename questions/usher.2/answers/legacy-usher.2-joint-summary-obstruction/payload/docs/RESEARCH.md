# Selection, prior work and remaining questions

## Repository and catalogue screen

The selected item is `usher.2`, from Turakhia et al. (2021), DOI [10.1038/s41588-021-00862-7](https://doi.org/10.1038/s41588-021-00862-7): representing the uncertainty caused by incorporating several samples sequentially. The source is the placement-uncertainty discussion, pp. 812–813.

Main was inspected at `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Local searches of question IDs and UShER/history-DAG/larch/sequential-placement names found no previous directory for `usher.2`. The parent audit reviewed the available branches and 286 PRs, including open and closed work. It found no previous Incremental reconstruction question package, but did identify relevant parity work in [PR #189](https://github.com/vltanh/phylogenetics-open-questions/pull/189), which is explicitly credited. No `questions.tsv` status is changed.

PR #189 concerns laws of gene trees and identification of a clade probability from restricted-tree observations. We inspected its README and selection notes at branch `research/burleigh2006-complete-coverage-20261129`, commit `fa2756e8f0e31e6de37f515f75dab0163885733d`. The shared method is parity cancellation. Here the observations are site-pattern histograms and the target is a change in pairwise parsimony rankings on explicit fixed-backbone extensions. The distinct Fitch calculation is the proposed contribution, not the parity trick itself.

## Literature disposition

| Source | Established earlier | Consequence for selection |
|---|---|---|
| [UShER (2021)](https://www.nature.com/articles/s41588-021-00862-7) | Single-query BPS; enumeration of sequentially equally parsimonious placement trees; the paper itself warns sequential insertion can be worse than de novo inference. | Neither tie enumeration nor a generic greedy-failure example would be new. The broader question remains partially addressed. |
| [Fischer, Non-hereditary Maximum Parsimony trees (2012)](https://doi.org/10.1007/s00285-011-0458-9), [primary abstract](https://pubmed.ncbi.nlm.nih.gov/21842167/) | MP trees need not have MP restrictions; compatible MP quartets need not yield an MP supertree. | A non-heredity obstruction was rejected as rediscovery. |
| [Dumm et al., history sDAGs (2023)](https://pmc.ncbi.nlm.nih.gov/articles/PMC10600060/) | Compact representation and combinatorial extension of ensembles, plus trimming by additive scores. | Compact joint parsimony representation is established prior work. |
| [Barker et al., larch (2025 preprint)](https://pmc.ncbi.nlm.nih.gov/articles/PMC12636427/), DOI [10.1101/2025.10.29.685337](https://doi.org/10.1101/2025.10.29.685337) | Directed exploration of parsimonious ensembles with history DAGs and matOptimize. | We do not claim ensemble exploration itself new or invalidated. |
| [Howard-Snyder et al. (2025)](https://pmc.ncbi.nlm.nih.gov/articles/PMC12582588/), DOI [10.1109/TCBBIO.2025.3595782](https://doi.org/10.1109/TCBBIO.2025.3595782) | Studies deviations from MP in densely sampled data and develops clade-support estimation. | The general uncertainty problem is not an untouched blank slate. |
| [Hendy, Penny and Steel (1994)](https://pmc.ncbi.nlm.nih.gov/articles/PMC43572/) | Fourier/Hadamard methods for phylogenetic site-pattern information. | Parity is standard mathematical machinery; no claim to invent it. |
| [Wilde and Fischer (2026)](https://link.springer.com/article/10.1007/s00026-026-00848-4) | Characterizes trees with the same fixed-score `A_k` alignment, including parity restrictions on NNI paths. | Related parsimony/parity literature, but the object and target differ from equality of proper site histograms with rank reversal. |

The exact prior texts were searched/read on 29 November 2026 (client date). Queries included combinations of UShER, sequential uncertainty, history DAG, larch, parsimony non-heredity, Fourier/Walsh, parity, proper marginals, k-dissimilarity and limited discrepancy search. Search found no exact prior theorem matching the uniform histogram/ranking construction. This is a provisional novelty assessment, not proof of priority.

The formal proof uses the standard Fitch recursion, including the independently encoded Sankoff parent-state specification. The primary classic reference is Fitch (1971), [DOI 10.2307/2412116](https://doi.org/10.2307/2412116).

## Precisely established

For every n≥4, the even and odd parity alignments on n query taxa have identical histograms on all proper subsets. With three all-zero references, a query comb and a balanced-four-subtree-on-a-spine reverse their parsimony ranking with score gaps ±1. Repetition produces an arbitrary integer magnitude. The full family of single-deletion histograms is explicitly defined and proved equal in Lean; the no-decoder theorem does not assume a collision.

The evidence rules out a universal exact score or ranking decoder from these histograms. It does not prove that the two trees are globally optimal among all extensions. The data are complete binary characters, potentially highly homoplastic, with 2^(n−1) sites. The records are aggregate histograms, without common site identifiers joining marginal entries. Data retaining those identifiers are a different experiment.

## Stopped or corrected routes

1. **Greedy non-heredity:** rejected because Fischer already establishes it.
2. **Homoplasy-budget discrepancy search:** a telescoping bound on cumulative local regret was derived, but the pruning guarantee is weaker than conventional exact parsimony branch-and-bound with prefix-score/new-state lower bounds. The route is not claimed as a new algorithm; see [XMP (2011)](https://academic.oup.com/bioinformatics/article/27/10/1359/259975) and [limited discrepancy search (1995)](https://ijcai.org/proceedings/1995/80).
3. **Arbitrary-tree shape formula:** a preliminary formula incorrectly identified the signed Fitch cost with the signed ambiguous-root count for every shape. The balanced-four case disproves it: the signed vector is (-3,−3,6,2), not (-3,−3,6,6). That formula and its supposed global-optimum characterization were withdrawn. The published draft uses only the corrected two-family recurrence, with n=4 handled separately. Independent checks caught this before publication.

## Highest-value next steps

1. Characterize low-homoplasy, mutation-tree or other model classes where efficient summaries do suffice. This would connect the negative result to practical viral placement.
2. Determine the smallest number of sites needed for an all-proper-marginal rank obstruction; the current uniform construction is exponential.
3. Design calibrated joint uncertainty methods retaining the original columns, potentially using history DAGs. No generic confidence bound or unsupported posterior interpretation is offered here.
4. Complete Lean elaboration, kernel/axiom checks and the independent comparator before describing the formalization as machine-verified.
5. Obtain specialist novelty and mathematical review before external submission. No authors were contacted, and the package has not been externally submitted.
