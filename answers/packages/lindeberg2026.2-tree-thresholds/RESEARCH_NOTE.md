# Source review

## Problem

[Inferring DAGs and phylogenetic networks from least common ancestors](https://doi.org/10.1016/j.tcs.2026.116114) asks in Section 9, page 22, for an extension of (X1) and (X2) to fixed classes, in particular a nonrecursive description for trees. Definition 4 distinguishes strict and equal comparisons by reachability in the original relation. Definition 49 adds the requirement that the LCAs named by an incomparable pair both exist. Section 2 permits leaves with several parents. The binary specialization in the manuscript requires leaves of indegree one, apart from an isolated single-leaf root.

Theorem 16 of that paper gives the closure rules, Definition 22 states (X1) and (X2), and Theorems 31 and 53 cover unrestricted realizability. For a tuple, adding every label named in the input to the support brings in the endpoint implications used in the paper's auxiliary relation. Only raw return paths are used to decide strictness. The optional comparable relation in this package extends the input language.

## Cluster methods

[Hellmuth, Schaller and Stadler](https://doi.org/10.1007/s12064-023-00398-w), Lemma 35 and Observations 11 and 12, relate network LCAs to descendant clusters. [Lindeberg and Hellmuth](https://doi.org/10.1007/s11538-025-01419-z), Lemma 3.1, characterize minimal common ancestors in a DAG using the children of a vertex. In the local certificate the sets at the vertices are variables. Obligations for singleton labels force those sets to equal the true descendant sets. This permits a class test on candidate arcs and the projection to a cover table with a prescribed outdegree bound. Distinct vertices can have the same cluster in an arbitrary DAG or during binary expansion.

[Hellmuth, Lindeberg and Moulton](https://arxiv.org/abs/2606.16963) study how much of a graph its full LCA relation determines. The fixed-class question asks for existence with partial data. A complete query in the manuscript specifies a profile only on a chosen support. Its realization may have any number of additional well-defined pair LCAs.

## Trees

[Aho, Sagiv, Szymanski and Ullman](https://doi.org/10.1137/0210030), pages 410–411, extend recursive BUILD to strict, weak, equal, comparable and incomparable LCA comparisons. The forced-cherry substitution in the manuscript handles their distinct-endpoint convention on page 405. [Ng and Wormald](https://doi.org/10.1016/0166-218X(95)00074-2), Sections 1 and 2, treat triples and fans. [Moore and Prosser](https://arxiv.org/pdf/1401.3438), Sections 3 and 4, use ultrametric constraint propagation on LCA depths for supertrees. The distance convention here puts leaves at zero and ranks ancestors higher. The tree statements concern the simultaneous greatest bounded distances for the source comparisons and the height optimum obtained by one translation.

## Effective scope

The spectrum is finite for each fixed leaf set. A uniform procedure for filling it from a membership test alone would contradict the delayed class in the manuscript. The counterexample uses Mathlib's [bounded evaluator](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Computability/PartrecCode.lean) and [halting theorem](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Computability/Halting.lean). The explicit tree, bounded-outdegree and binary tests need no class oracle.
