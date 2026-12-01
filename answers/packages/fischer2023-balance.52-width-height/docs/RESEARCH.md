# Repository and literature screen

Screen performed November 29–30, 2026, before selecting question .52. Negative search findings are bounded by the sources and queries below; they are not a claim of exhaustive historical priority.

## Scope and definitions

The catalogue question is `fischer2023-balance.52`, maximum width over maximum depth. The author-maintained [fact sheet](https://treebalance.wordpress.com/maximum-width-over-maximum-depth/) explicitly lists recursiveness, the arbitrary-tree maximum, and the binary non-power-of-two maximum and maximizing trees as open. Width counts **all vertices** at a fixed root depth. Height is the **actual** maximum root depth. Trees have no unary vertices. The ratio is considered for `n≥2`; the recursive extension assigns the one-leaf tree ratio zero.

The original 2014 definition predates the 2023 open-question survey. The source screen included:

| Primary source | Role and observed scope |
| --- | --- |
| Colijn and Gardy, [Phylogenetic tree shapes resolve disease transmission patterns](https://doi.org/10.1093/emph/eou018), 2014; [publisher PDF](https://academic.oup.com/emph/article-pdf/2014/1/96/23677457/eou018.pdf) | Original width/depth statistic; no general extremal characterization identified. |
| Fischer et al., [Tree Balance Indices: A Comprehensive Survey, Chapter 23](https://doi.org/10.1007/978-3-031-39800-1_23), 2023; [survey preprint](https://arxiv.org/pdf/2109.12281) | Source of the question and conventions. The preprint and author fact sheet were inspected; the complete paywalled final chapter was not available. |
| [Author fact sheet for maximum width over maximum depth](https://treebalance.wordpress.com/maximum-width-over-maximum-depth/) | Still lists the target problems as open at the access date. Known minimum and power-of-two binary maximum were excluded from novelty claims. |
| Fischer, Hamann and Wicke, [Metaconcepts of Rooted Tree Balance](https://doi.org/10.1007/s11538-025-01509-y), 2025, Definition 2.3 | A fixed finite-dimensional state and symmetric child update define recursiveness; the definition does not require fixed bit storage. |
| [treebalance package reference manual](https://stat.ethz.ch/CRAN/web/packages/treebalance/refman/treebalance.html) | Confirms the computational convention for the index; implementation alone does not settle its extrema. |
| [Kersting, Wicke and Fischer, 2025 article](https://pmc.ncbi.nlm.nih.gov/articles/PMC11867160/) | Survey of balance behaviour under models; no resolution of the target extremal question identified. |

Searches used the exact statistic name, combinations with `maximum`, `extremal`, `recursive`, `binary tree`, and the survey authors, together with 2025/2026 updates. Recent results were checked against primary sources when relevant. No source answering the full question .52 was identified. This package therefore claims a solution, rather than labeling it merely a rediscovery from literature. The elementary arbitrary-tree star conclusion is not presented as an independent historical-priority claim.

## Repository screen

The catalogue, existing solution directory names, main-branch files and history were inspected. The substantive source snapshot used here is commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

All-state pull-request search queries included:

```text
repo:vltanh/phylogenetics-open-questions is:pr
  "fischer2023-balance.50" OR "fischer2023-balance.52"
  OR "modified maximum difference" OR "width over"

repo:vltanh/phylogenetics-open-questions is:pr
  "fischer2023-balance.52" OR "maximum width over maximum depth"
  OR "width-height"
```

No matching earlier attempt for .52 was returned. Branch searches for `width` and `balance.52` likewise returned no matching branch. The main-branch catalogue still marked .52 open. Question .50 was screened as an alternative and left untouched after .52 yielded a complete constructive route.

The repository **already contains work on question .48** in [fischer2023-balance.48-maximum-width](https://github.com/vltanh/phylogenetics-open-questions/tree/0960bcc7ac47dc7e28b8be676aaefecac5665507/fischer2023-balance.48-maximum-width). We did not select .48 as a new problem. Its unconstrained width result, frontier budget, greedy inversion, profile recursion and counterexample are explicitly credited. The eight required Lean modules are copied without changes; their hashes are in `docs/vendor-sha256.json`.

## What is new relative to .48

The lower budget `2j+wt(2^k−j)` alone says nothing about fitting the requested leaves below a fixed height. For exact height `h`, the additional necessary lower term is `h−k−1`, and the independent upper budget is `2^k+(2^(h−k)−1)j`. The new proof realizes every intermediate leaf count while preserving the specified frontier and exact height.

This proves that maximum width and minimum height are simultaneously attainable, with a widest **last** level. It yields the maximum ratio for every `n`, the last-two-level characterization of all maximizing binary shapes, and a practical optimizer for prescribed height. Unconstrained width and profile coding are supporting prior results, not new contributions.

## Review boundary

The coordinating agent independently enumerated all level profiles through 20 leaves before inspecting the implementation, then reviewed the new theorem sources and the paper. The authoring agent checked the imported theorem statements, rational coercions, actual-tree constructors, statement correspondence and computation results. The integration review repaired the Lean proofs on pinned Mathlib. The pinned build and local axiom audit passed for all 27 Solution targets and 746 library declarations. Comparator and NanoDa replay and external peer review remain pending.
