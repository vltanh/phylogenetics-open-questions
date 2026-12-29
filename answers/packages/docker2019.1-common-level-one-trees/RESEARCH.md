# Source question and scope

[Döcker, Linz and Semple (2019)](https://doi.org/10.1016/j.tcs.2019.09.003) ask in Section 5, page 145, for the complexity of Common-Tree-Containment on two level-one networks. Their Section 2 specifies a simple rooted binary acyclic digraph. A switching keeps one incoming arc per reticulation. Suppress unary vertices, discard unlabelled dead ends and remove unary roots. Observation 2.2 equates switching trees with the full display set. The embedding root may lie below the network root. All inputs have the same leaf labels.

The [2024 display-set characterization](https://doi.org/10.1016/j.aam.2023.102595) in Theorem 5.1 tests the structure of an explicit tree set. Observation 5.2 treats trivial reticulations and the size of an individual display set. The intersection problem starts from graphs whose sets may be exponentially large. A common tree for each pair need not give any tree shared by the family. The [paper](docs/paper.pdf) gives a three-taxon example.

## From a gall to a signed graph

[Tarjan's block decomposition](https://doi.org/10.1137/0201010) locates each gall. Both parent choices use every outgoing bridge exactly once. The resulting frames substitute the same child label sets. At an internal fork of a frame a cluster spans whole child sets. A cluster strictly inside one child can only originate there. Recursing locates the unique block that can affect the cluster. Thus all possible clusters are covered by the all-zero and all-one trees.

A cluster present in both extremes gives the constant one, and absence in both gives zero. A difference gives the supplying switch or its complement. The [interval method for comparing trees](https://doi.org/10.1007/BF01908061) lets each pair of extreme trees from the reference and another input be compared without listing each cluster's members. Grouping interval keys by stable bucket passes gives linear work per network comparison. Agreement of indicators is an XOR equation. An odd closed walk certifies infeasibility. Otherwise propagate a witness, count free components visible in the reference, and minimize the sum of switching costs one component at a time.

## Why the family can be returned as one network

For each reticulation the clusters that change between its choices are connected by crossings. On a gall with both sides occupied, the bottom attachment on either side joined to the sink child gives a crossing pair. Every changing cluster crosses a member of that pair. On a gall with one occupied side the analogous pair uses the entire side and the last attachment joined to the sink child. A triangular gall changes no cluster.

Crossing clusters that can both occur in a network must depend on the same switch. Otherwise some assignment would display both. The crossing connections therefore let any combination of successful bit values in the reference be realized independently in every other network. This gives the fixed-coordinate description and a level-one network representing the intersection. It applies to independent graph inputs. The reduction and cost arguments also permit deliberate sharing of switch names, where this description need not hold.

The alternative compiler compares rooted-triple readouts. [Aho and coauthors](https://doi.org/10.1137/0210030) give classical reconstruction background. [Hellmuth, Schaller and Stadler](https://pmc.ncbi.nlm.nih.gov/articles/PMC10564800/) discuss clustering systems of phylogenetic networks. The paper gives the direct triple argument and uses cluster isomorphism for the linear algorithm. Higher-level blocks, varying taxon sets and nonbinary input graphs lie outside the decision result.
