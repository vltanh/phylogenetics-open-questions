# Source audit and remaining work

## Selection

The older candidate routes inspected were `jin2007.1` (fixed-tree parsimony network augmentation), `phipps2012.1/.2` (minimum-face circular split networks), and `bordewich2020.9` / `huber2023-orienting.2` (stack-free orientation). No reduction or algorithm was established for those targets in this pass. None is being marked solved or claimed by this package.

`docker2019.1` was selected because its level-one hypothesis yields an explicit finite structural route with a complete algorithm: every triple encounters a first separating block, and each block has only two local switching outcomes. The 2019 source specifically asks the two-network complexity question at the end of Section 5. Existing open PRs in this repository did not cover this question at selection.

## Primary sources inspected

- Döcker, Linz, Semple, *Displaying trees across two phylogenetic networks*, TCS 796 (2019), 129–146, DOI 10.1016/j.tcs.2019.09.003. Author manuscript https://www.math.canterbury.ac.nz/~c.semple/papers/DLS19a.pdf. Section 2 supplies the binary graph/display conventions; Section 5 leaves common-tree containment for two level-one networks open.
- Döcker, Linz, Semple, *Hypercubes and Hamilton cycles of display sets of rooted phylogenetic networks*, AAM 152 (2024), 102595, DOI 10.1016/j.aam.2023.102595; https://arxiv.org/html/2211.06549v2. This establishes display-set hypercube structure and reconstruction from explicit collections. Observation 5.2 credits prior work for removal of trivial reticulations and the `2^k` display-set size. Those are not claimed as new here.
- Aho, Sagiv, Szymanski, Ullman, *Inferring a tree from lowest common ancestors...*, SIAM J. Comput. 10 (1981), 405–421, DOI 10.1137/0210030. Classical lineage/triple reconstruction background.
- Hellmuth, Schaller, Stadler, *Clustering systems of phylogenetic networks* (2023), https://pmc.ncbi.nlm.nih.gov/articles/PMC10564800/. Primary-source discussion explicitly credits the tree determination by rooted triples and describes level-one cluster structure.

A primary-source search found no intervening common-intersection parity algorithm. This search is not a certification of novelty or an exhaustive review of every later paper.

## Established mathematical route

1. Concrete two-frame substitution model includes every binary gall by the two retained-arc frames; ordinary forks have identical frames.
2. Three-taxon restriction fold agrees with ordinary realization followed by pruning and unary suppression.
3. Disjoint child labels imply disjoint query supports.
4. A full-support child absorbs the query; otherwise all child restrictions are fixed by supports of size at most two.
5. Each triple is therefore constant or unary in a single switch.
6. Comparing unary state indicators yields signed parity edges. An arbitrary number of networks is handled by comparison to one reference network.
7. Active switch values characterize equality of the resulting readout; odd signed walks are no-certificates.

Items 2–7 are covered by Lean proof drafts, with item 1 as the explicit graph-to-model background boundary. No theorem assumes the desired unary dependency as a hypothesis.

## Remaining obligations

- Compile and repair the draft Lean source, run the axiom audit, and run the sandboxed Comparator. None was run in this pass, as requested.
- Formalize a raw labelled DAG, Tarjan block extraction, the gall-to-frame conversion, and the classical triple-to-isomorphism interface.
- Refine the Python LCA implementation and signed-component counting/optimization into formal algorithms. Their global claims currently have hand proofs plus exact finite tests, not kernel proofs.
- Independent specialist and novelty review.
- Higher-level/nonbinary/unrooted/missing-taxon variants are not settled here.

The solver's `2^c` count is for distinct common trees, not switching tuples: only free constraint components visible in the first network contribute. Visibility uses unequal rooted restriction values, so child swaps and triangle galls do not create false degrees of freedom.
