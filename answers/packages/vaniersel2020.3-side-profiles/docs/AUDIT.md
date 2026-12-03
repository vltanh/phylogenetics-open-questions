# Source and verification record

Van Iersel, Moulton and Murakami, Section 6, p. 28, ask for reconstruction in the simple, binary, unrooted, unit-edge model of Definition 2.1. Section 5.2.2 and Fig. 6 define the pendant form by four chain lengths indexed relative to the one nontrivial attachment. The paper leaves the numerical meaning of “enough” open. Our counterexample addresses their pendant-shape test; we supply a separate positive threshold with an explicit quantifier. [Published source](https://doi.org/10.1016/j.aam.2020.102075)

Huber et al. define the colour replacement in Section 5.1 on pp. 150–151 and prove the swap preserves shortest distances in Lemma 8. Corollary 3 and Theorem 4 characterize the reduced networks. Their Conjecture 1 on p. 160 extends to macarons. The previously catalogued manuscript supplies this extension with a count-recovery proof. Its Palomar targets model finite incidence charts and the paper supplies the graph-to-chart bridge. Both manuscript dependencies have the same ambient network class and compare to all label-preserving competitors in the class. The present package credits these dependencies separately, and does not ascribe the macaron lift to the published article. [Published article](https://doi.org/10.1016/j.dam.2021.09.026) · [Existing repository proof](https://github.com/vltanh/phylogenetics-open-questions/tree/2b251263fd852bebe337fac1150d232635b4c5f3/answers/packages/huber2022.3-macaron-suppression)

The catalogue previously classified the 2020 question as Partial in its record of the reduced published answer. It links an additional manuscript for huber2022.3, with a legacy partial relationship to the 2020 row. We retain both. The combined answer relates the complete earlier individual criterion and the new local theorem to the two parts of the 2020 question. A search of the repository, all-state PR titles and bodies, and the primary literature found no previous classification of all universally sufficient sets of side-count triples. The published colour-swap examples already supply the constituent ambiguity witnesses.

## Translation

The draft uses finite simple graphs of binary degree and finite labels with injective placement. Connectedness is represented by vertex-simple paths. A level bound is imposed on every induced biconnected set by counting each edge once. This agrees with imposing it on maximal blobs because every such set lies inside a maximal blob and connected subgraphs have no larger cycle rank. Shortest distance is Mathlib's graph distance. Label-fixed isomorphism quantifies over vertex equivalences preserving every adjacency and label.

A profile is represented by three injective strand paths between the same distinct poles, with pairwise disjoint interiors, distinct first edges, and their vertex support. Their lengths are the port counts plus one. Rank saturation (Lemma 1) makes each such embedded theta an entire blob. Sorting gives its unordered side data. The universal quantifier ranges over every rule on triples and every network with at least two taxa. The graph with one taxon is the trivial singleton under the source convention.

| Manuscript | Lean target | Coverage |
|---|---|---|
| Lemma 1 and existing full criterion | ambiguity_forces_type | Ambiguity forces one of three profile types |
| Theorem 2 | sharp_rule | Exact statement for all sufficient sets |
| Theorem 2 | single_blob_witness | Each forbidden type has a graph with exactly one theta and a competitor |
| Corollary 3 | two_ports_suffice | Lower bound on the sorted middle count |
| Corollary 3 | six_taxon_witness | The two nonisomorphic graphs and explicit matrix |

All five library proofs are unfinished. The five Challenge placeholders are by design. The manuscript converts the one-port-per-side example to the three pendant reductions and gives the linear-time test. The Lean source does not formalize runtime or a pendant-reduction operation.

## Executed checks

The Python checker generated twelve pairs of graphs with two or three groups of two or three labels, verified their binary degrees, connectivity and level, and extracted their full shortest matrices by breadth-first search. It found every bridge by deleting it and testing reachability, followed the strands in each rank-two component and compared a label-fixed invariant distinguishing each pair. The six-taxon matrix was checked separately. PDFLaTeX ran twice; PDF text extraction and static Palomar source/metadata and equality of the five target headers were checked. Lean compilation, kernel checking, axiom audit, comparator and registry submission were deferred.
