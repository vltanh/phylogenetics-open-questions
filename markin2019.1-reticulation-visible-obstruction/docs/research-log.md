# Research and source audit

Status: **Partial**. Audit date: 2026-11-29 (America/Chicago).

## Selection

`li2014.3` was initially considered because it asked for a polynomial common-cluster preprocessing algorithm. PRs [#51](https://github.com/vltanh/phylogenetics-open-questions/pull/51) and [#52](https://github.com/vltanh/phylogenetics-open-questions/pull/52) already contain draft solutions; it was excluded before new research.

The cophylogeny candidates `libeskindhadas2009.2` and `.3` were excluded after finding PRs [#171](https://github.com/vltanh/phylogenetics-open-questions/pull/171) and [#236](https://github.com/vltanh/phylogenetics-open-questions/pull/236). `markin2019.1` had no matching existing path, commit, branch package, or PR. The complete repository scope is recorded in `selection-audit.md`.

## Primary sources checked

1. Markin and Eulenstein, [WABI 2019 paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol143-wabi2019/LIPIcs.WABI.2019.12/LIPIcs.WABI.2019.12.pdf), DOI [10.4230/LIPIcs.WABI.2019.12](https://doi.org/10.4230/LIPIcs.WABI.2019.12). Checked planted root, binary degrees, displayed-tree definition, original positive integer weighted objective, Definition 1 (`C` separation), Definition 12 (reticulation reordering), Theorems 2/11/13 and Corollary 14. Theorem 13's proof is omitted in that source; its hypotheses are tree-child and minimal display. Our graph is outside tree-child and is globally reticulation-minimal, so the result does not contradict the stated theorem.
2. Cardona, Ribas and Pons, [Generation of Orchard and Tree-Child Networks](https://link.springer.com/article/10.1007/s11538-023-01239-z), Sections 2-3. Checked the planted root, literal cherry and reticulated-cherry reductions, and terminal root-to-single-leaf convention.
3. [RF-Net 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC9004648/) was checked as later primary work using RF embedding costs; no extension of the structural consensus reordering theorem was located.
4. Weller and Zeh, [When Many Trees Go to War](https://dmtcs.episciences.org/17684/pdf), was inspected for the separate general cluster-reduction question. Its report of an unpublished many-tree cluster counterexample is not used to prove this result.

Search phrases included the exact Markin paper title, `RF-Network Pareto`, `reticulation-visible cluster reduction`, `reticulation-visible consensus clusters`, and `Pareto RF-Net reticulation-visible`. Both available web search systems were used. No published answer to the precise structural extension was found. This is a bounded search and does not certify novelty or first priority.

## Route and stopping decisions

A brief attempt sought a stronger weak-Pareto obstruction: a reticulation-visible 5-leaf, 3-reticulation graph with three distinct inside and three distinct quotient rooted triples under a common cluster. One million generated graphs yielded no such witness. This was exploratory search, not an exhaustive exclusion or theorem, and it was stopped.

The structural extension has a simpler obstruction. In the 42nd graph of a separate seeded search, a 5-leaf, 2-reticulation graph displayed three distinct inputs sharing a cluster, had no cluster cut, and had no eligible reticulation-ordering path. The final proof needs no stochastic search: a fixed 15-arc certificate and short generic counting/metric arguments suffice.

An independent reviewer checked directed paths, bridge deletion, all four switchings by literal pruning/suppression, the RF matrix, and the no-adjacent-reticulation-tail condition. That review also found a complete orchard reduction sequence. A preliminary mistaken assertion that only one vertex had hardwired cluster C was corrected before writing the paper: there are exactly three such vertices and four candidate incoming arcs, all checked.

The weighted optimum was strengthened to `min(4*we, 2*wr)` and the exact optimality threshold `wr <= 2*we`. The lower bound works for arbitrary literal switching decoders, avoiding a hidden assumption about the number of clusters in malformed outputs.

## Remaining question

The strong source reordering conclusion fails on reticulation-visible orchard networks. Weak Pareto (existence of a separated optimum) and the source property concerning consensus clusters in all nearest embeddings are not settled in general by this package. Five-leaf minimality, arbitrary leaf-count extensions, and a separated competitor construction for this particular instance are not claimed.

## Formal status

Complete Lean source drafts were compared with the paper and reviewed by agents. Compilation, kernel verification, axiom audit execution, Comparator and NanoDa execution were not performed, as permitted by the user. No independent human review, source-author endorsement, Palomar submission or acceptance is claimed.
