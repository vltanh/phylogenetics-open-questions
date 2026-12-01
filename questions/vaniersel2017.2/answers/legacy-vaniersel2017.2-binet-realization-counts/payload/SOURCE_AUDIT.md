# Source and novelty audit

## Original question

L. van Iersel, V. Moulton, E. de Swart and T. Wu, *Binets: fundamental building blocks for phylogenetic networks*, Bulletin of Mathematical Biology 79 (2017), 1135–1154. [DOI](https://doi.org/10.1007/s11538-017-0275-4), [arXiv](https://arxiv.org/abs/1701.08995).

The concluding discussion asks how many binary level-1 networks display a dense compatible binet collection. The paper gives compatibility results, reticulation-number invariance and the local gall transformation preserving binets. The current checkpoint addresses the counting direction and does not rebrand those published results as new.

## Background grammar and conventions

M. Bouvel, P. Gambette and M. Mansouri, *Counting phylogenetic networks of level 1 and 2*, Journal of Mathematical Biology 81 (2020), 1357–1395. [DOI](https://doi.org/10.1007/s00285-020-01543-5), [version 3](https://arxiv.org/abs/1909.10460v3), §5.1.

The relevant published grammar is a leaf, an unordered binary fork, or a gall with a bottom subtree and an unordered pair of ordered side-subtree lists, nonempty in total. We use simple networks with no parallel arcs and no empty-sided two-arc cycle. The authors' publication page explicitly notes that an earlier version allowed parallel edges; the version-3 convention matters. Its unconditional totals 1, 3, 36, 723 and 20,280 agree with the independent enumerator on one through five leaves.

The formal grammar orders the fork children and the gall sides by the minimum taxon, with the first gall side nonempty. It retains the order of attachments along each side. The relation `R(a;b)` points from a high taxon to a taxon below the reticulation. Leaf labels are natural numbers in Lean and mapped from input strings in Python.

## Search and exclusion record

The repository directory list and `drafts.tsv` were inspected before selection. Existing work on Willson distance questions, Li's soft-cluster reduction, Pardi's canonical/NELP question, Althaus general costs, parsimony bounds and blob-tree reconstruction was excluded. No existing attempt at `vaniersel2017.2` was found at selection time.

Primary-source web searches for binet realization counting and the named question found the original paper, unconditional network enumeration and related compatibility/identifiability work. They did not identify a published complete solution to the conditioned counting question. This is a limited novelty assessment, not proof that no such work exists. The package itself stops short of resolving that question.

## Formal and graph boundaries

The graph-to-root-grammar interpretation is established background, not an assumption equating a new count with a recurrence. The new source statements use explicit maps on the grammar and its actual pair relation. A separately written checker expands concrete DAGs and verifies the restriction convention through four taxa. Neither the citation nor this finite check supplies the unfinished canonical-profile fibre transport.

Review date: 2026-11-29. No original author was contacted or asked to endorse the work.
