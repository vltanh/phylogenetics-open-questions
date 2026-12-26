# Steiner labeling on arbitrary trees

[Ravi and Kececioglu](https://doi.org/10.1016/S0166-218X(98)00079-1), Section 2, optimize over a set of exact medians of input leaf subsets. The regular-tree bound is their Theorem 1. Section 4 asks for the performance of this algorithm on arbitrary trees. The objective here is total length.

[Wang, Jiang and Lawler](https://www.cs.cityu.edu.hk/~lwang/research/alg96.pdf), Lemma 1 and Theorem 3, bound the cost of a lifted tree by the finite-leaf factor. Every lifted labeling uses labels in the candidate set, so the same algorithm inherits this guarantee. The paper presents the proof at regular degree. At a vertex of arity d, its walk argument uses d minus one successive child boundaries, so the local comparison applies with the actual arity at each vertex.

[Wang and Gusfield](https://doi.org/10.1006/jagm.1997.0882) and [Wang, Jiang and Gusfield](https://doi.org/10.1137/S0097539796313507) study component approximation schemes. [GESTALT](https://doi.org/10.1007/3-540-48452-3_8) uses practical variants of subset-median labeling. Sampling only part of the candidate pool or substituting approximate medians requires a separate analysis.

The [companion star obstruction](../ravi1998.2-small-subset-median-barrier/docs/paper.pdf) applies to every fixed subset budget of at least two. The lower bound covers all tied medians in a supplied metric table. Its alphabet grows with the instance.
