# Source audit for jansson2012-complexity.2

| Source and location | Verified scope |
| --- | --- |
| [Jansson, Lemence and Lingas 2012](https://doi.org/10.1137/100811489), §§3, 5 and 6, especially pp. 286–289 | MinRS minimizes internal vertices of a rooted tree displaying a consistent triplet set. Section 3 reduces graph coloring to MinRS using two leaves per graph vertex. The reverse direction is open in §6. The §5.1 algorithm colors a graph of current Aho components by immediate conflicts and recurses. Theorem 5.1 gives a family where that rule misses better trees. The draft derives a structural exact class and a simultaneous completion test. |
| [Aho, Sagiv, Szymanski and Ullman 1981](https://doi.org/10.1137/0210030), tree construction, and [Semple 2003](https://doi.org/10.1016/S0166-218X(02)00250-0), Corollary 3.3 and §4 | Gives the recursive compatibility check and characterization of root partitions into unions of Aho components. Semple enumerates minor-minimal compatible trees. The present goal minimizes the number of internal vertices. |
| [Jansson, Rajaby and Sung 2018](https://doi.org/10.3934/medsci.2018.2.181), §3 and §5 | Uses a weighted component recurrence in the exact MinRS algorithm and reviews the two-copy graph hardness special case. This is the general exact algorithmic baseline. |
| [Björklund, Husfeldt and Koivisto 2009](https://doi.org/10.1137/070683933), Lemma 7 and Proposition 1 | Gives the independent-set cover identity and an exact chromatic-number algorithm in time \(2^m\) times polynomial factors for \(m\) graph vertices. Our ordinary graph instances under the root certificate have at most \(n/2\) vertices. |
| [Pe'er, Pupko, Shamir and Sharan 2004](https://doi.org/10.1137/S0097539702406510), character and graph-sandwich formulation, and [Bernardini, Bonizzoni and Gawrychowski 2021](https://doi.org/10.1007/978-3-030-83508-8_13), §§2–3 | Gives polynomial-time laminar completion for incomplete binary directed characters, with a later linear-in-matrix-size bound. Our general decision reduction puts one such character on each chosen color group, after the group is selected. |

The repository, all-state snapshot, and live PR searches checked the exact ID,
MinRS, BUILD, Chromatic Number, and partial-character completion keywords.
No PR targeting this ID appeared. [#86](https://github.com/vltanh/phylogenetics-open-questions/pull/86)
improves the weighted component recurrence for the adjacent running-time
question. [#10](https://github.com/vltanh/phylogenetics-open-questions/pull/10)
gives an unbounded ratio for coloring-augmented BUILD in the approximation
question using internal triplets inside some root blocks. Our smaller
construction shows a linear ratio for flat blocks and exact optimum three,
and is used to show the limits of the root certificate. [#43](https://github.com/vltanh/phylogenetics-open-questions/pull/43)
and [#93](https://github.com/vltanh/phylogenetics-open-questions/pull/93) concern
minimizing additional displayed triplets rather than internal vertices.
