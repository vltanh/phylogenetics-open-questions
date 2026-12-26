# Prior work and novelty audit

**Question:** `nakhleh2005-networks.1`, Network structure and enumeration, 2005.  
**Catalogue status:** Partial. **New scoped theorem:** Claimed.  
**Audit:** 29 November 2026 (America/Chicago), with a final repository recheck on 30 November UTC.

## Original question and conventions

The catalogue asks: “Enumerate the numbers of trees and of clusters induced by a phylogenetic network.” Its source is Section 7 of Luay Nakhleh and Li-San Wang, *Phylogenetic Networks: Properties and Relationship to Trees and Clusters*, Transactions on Computational Systems Biology II, LNBI 3680, 82–99 (2005), [DOI](https://doi.org/10.1007/11567752_6), [author-hosted full paper](https://www.cs.rice.edu/~nakhleh/Papers/LNCS_TCSB05.pdf).

The primary paper was inspected, including its network/time definitions, tree induction, and conclusion. Section 2.2 defines tree clusters using edges. For a displayed tree whose root has outdegree two and no stem, the full leaf set is therefore excluded. The manuscript and Lean principal target count nonempty proper softwired clusters. They separately give the root-inclusive answer, which is larger by one. Distinct taxon sets are counted once, independently of the number of switchings realizing them.

The initial catalogue row already records the tree-counting result below and says that a comparable cluster-counting result is absent. That catalogue statement was treated as a lead to investigate, not as proof of novelty.

## Relevant published results

| Source | What is already known | Relationship to this draft |
| --- | --- | --- |
| Simone Linz, Katherine St. John and Charles Semple, *Counting Trees in a Phylogenetic Network Is #P-Complete* (2013), [DOI](https://doi.org/10.1137/12089394X), [author PDF](https://www.math.canterbury.ac.nz/~c.semple/papers/LSS13a.pdf) | Counting distinct displayed trees is #P-complete. | This answers the tree-counting complexity direction of the catalogue question. No tree-counting theorem is claimed as new here. |
| Leo van Iersel, Charles Semple and Mike Steel, *Locating a tree in a phylogenetic network*, Information Processing Letters 110, 1037–1043 (2010), [DOI](https://doi.org/10.1016/j.ipl.2010.07.027), [author PDF](https://www.math.canterbury.ac.nz/~c.semple/papers/ISSa10.pdf) | Section 4 states polynomial-time Cluster Containment for tree-child networks, crediting Huson, Rupp and Scornavacca's *Phylogenetic Networks*. General binary Cluster Containment is NP-complete. | Polynomial membership testing gives #P membership for the restricted counting class by guessing each taxon subset once. It does not count all distinct clusters. The draft does not infer unrestricted #P membership from an NP witness. |
| Philippe Gambette, Katharina T. Huber and Steven Kelk, *On the challenge of reconstructing level-1 phylogenetic networks from triplets and clusters*, Journal of Mathematical Biology 74, 1729–1751 (2017; online 2016), [DOI](https://doi.org/10.1007/s00285-016-1068-3), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC5420025/) | Section 4 gives exact cluster counts and bounds for level-1 networks. | These are valuable positive results for a restricted class. The present hard family can have unrestricted level; it is instead temporal, binary and normal, with reticulation depth at most two. |
| Leslie G. Valiant, *The Complexity of Enumeration and Reliability Problems*, SIAM Journal on Computing 8, 410–421 (1979), [DOI](https://doi.org/10.1137/0208032); Salil P. Vadhan, *The Complexity of Counting in Sparse, Regular, and Planar Graphs*, SIAM Journal on Computing 31, 398–427 (2001), [DOI](https://doi.org/10.1137/S0097539797321602) | Classical #P-completeness results for counting independent sets and related counting problems. | Counting independent sets supplies the source problem. The overall complexity statement uses polynomial-time Turing reductions. The new reduction itself needs only one query and polynomial-time integer postprocessing. |

The older containment paper uses some network terminology differently from the modern binary convention. The membership argument relies on its explicit **tree-child** statement, not on identifying its use of “normal” with the present one. This draft defines normal as tree-child with no shortcuts and proves both properties for its construction.

## New proposed contribution

For a loopless multigraph `G`, named parallel occurrences are allowed. A concrete **simple** phylogenetic network `N_G` has `n+m+2` leaves, `n+m` reticulations and `4n+4m+3` vertices. Its distinct proper cluster count is

```
2 * sum_{A subset V(G)} 2^{|cut_G(A)|}
  + sum_{v in V(G)} 2^{degree_G(v)} + m.
```

A complete disjoint-family coding proves this identity without counting duplicate switching witnesses. Triangle replication then turns the leading coefficient into twice the number of independent sets of an arbitrary source graph. One integer division extracts that count. Together with published cluster membership, this gives the claimed #P-completeness of exact cluster counting on binary temporal normal networks, even with contemporaneous leaves, reticulation depth at most two and `r=|X|-2`.

No cited source was found to contain this exact construction, identity or hardness consequence. That is a targeted search finding, not an exhaustive priority certificate. The general problem is #P-hard; its unrestricted counting-class membership remains outside the result, so the catalogue question stays **Partial**.

## Search scope

Primary-paper inspection was combined with searches using both available search engines. Queries included:

- `phylogenetic "counting clusters" "complexity"`
- `phylogenetic "number of clusters" "#P"`
- `"counting softwired"`
- `"softwired" "clusters" "counting" "#P"`
- `"phylogenetic" "clusters" "Ising"`
- `"number of clusters" "normal networks"`
- `"phylogenetic network" "clusters" "counting" "complete"`

The searches found tree-counting hardness, Cluster Containment hardness/algorithms, and level-1 cluster counts, but no matching general softwired-cluster counting hardness theorem. Hardwired clusters, multisets of edge descriptors, counting displayed trees and merely testing a given cluster were distinguished from the distinct softwired taxon-set problem.

`SELECTION.md` records the repository audit separately: the full main tree at the recorded SHA, all 287 PR titles/bodies/head names, all 307 initially listed branches, relevant existing papers and a final selected-question recheck. No prior attempt at this question was found in that scope. A broad cluster keyword hit, PR 264, concerns relabelled multiset RF moments and does not address this counting problem.

## Older candidates excluded after literature investigation

### `gusfield2004-fine.1`: site consistency on galled-tree data

The 2004 question asks for a linear-time site-consistency algorithm when the input matrix comes from a galled tree. Tetsuo Asano, Patricia Evans, Ryuhei Uehara and Gabriel Valiente subsequently published *Site Consistency in Phylogenetic Networks with Recombination*, in *Algorithmics in Bioinformatics*, chapter 2, pp. 15–26 (2006). The [author's bibliography](https://www.jaist.ac.jp/~uehara/pub/books.html) identifies the chapter; an [institutional research report](https://www.lab2.kuis.kyoto-u.ac.jp/keisan-genkai/reports/2007/NHC-Report-part-C.pdf) explicitly records the linear-time result for galled-tree data. The original question is in [Gusfield, Eddhu and Langley's paper](https://csiflabs.cs.ucdavis.edu/~gusfield/informs.pdf), Section 4.1.

This was excluded as answered in the literature. The bibliography and primary institutional report were checked; the full 2006 chapter was not independently proof-audited. No new algorithm for this solved question is claimed.

### `cardona2008-tripartitions.2`: a class separated by tripartitions

The question allows either **sets or multisets** of tripartitions and asks for a biologically meaningful network class where equality implies isomorphism. Gabriel Cardona, Mercè Llabrés, Francesc Rosselló and Gabriel Valiente, *Comparison of Galled Trees* (preprint 2009, published 2011), [primary preprint](https://arxiv.org/abs/0906.1166), [full PDF](https://arxiv.org/pdf/0906.1166), supplies such a result for the multiset alternative: Corollary 5 states that tripartition distance is a metric on 1-nested networks with hybrid indegree two and arbitrary permitted tree outdegree.

This class result addresses the requested existence question, so it was not selected for a new proof. It should not be read as a claim that ordinary tripartition **sets** separate every broader network class. The distinction between sets and multisets was preserved in the audit.

## Verification and attribution

The paper gives complete mathematical proofs of the new claims. The Lean graph, counting and reduction sources were independently source-reviewed and have no added axioms or admissions; they have **not been compiled or kernel checked**. Standard published complexity results remain explicitly cited background, rather than hypotheses disguised as novel formal theorems. `PROOF_SCOPE.md` identifies the remaining formalization boundaries precisely.
