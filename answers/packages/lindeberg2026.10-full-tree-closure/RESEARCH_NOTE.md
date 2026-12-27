# Source review

## Problem and conventions

[Lindeberg et al.](https://doi.org/10.1016/j.tcs.2026.116114), Section 9, “Matroids,” page 23, asks for the difficulty of finding a smallest closure representative of an entire network order. The constraints themselves are the ground elements. The objective is minimum cardinality. An inclusion-minimal set can have greater size.

Section 2 permits hybrid leaves and defines a network by its unique root. In the full order a label without a unique LCA is absent, including from the diagonal. This is why an input giving the whole order may still have a proper subset of pair labels in its support. Definition 4 tests whether a raw comparison is strict by looking for a reverse path in the raw relation. Using the reverse path in the saturated relation instead would accept inconsistent comparisons.

Definitions 12 and 13, Theorem 16, Proposition 21, Definition 40 and Theorem 44 of the same article give the cross rule, support behavior, full-order closure and its interpretation by intersection over realizations. The proof in the package constructs a network whose entire relation equals the specified profile, including the absence of every undefined pair. It applies that construction to prove the intersection formula for a realizable relation. The witness has no vertices of outdegree one.

## Nearby questions

[Seemann and Hellmuth](https://doi.org/10.1016/j.ejc.2018.02.013) minimize representative rooted triple sets with a closure over trees displaying those triples. Here the closure quantifies over DAGs even for an input order obtained from a tree. The comparisons may express equality through raw cycles.

[Hellmuth, Lindeberg and Moulton](https://arxiv.org/abs/2606.16963) study graph reconstruction and a sparse restriction to comparisons sharing a leaf. Their sparse recovery result assumes the 2-LCA property. The generators considered here may compare disjoint leaf labels and use singletons. The hardness construction supports disjoint nonsingleton labels and has many undefined pairs.

[The question on arbitrary realizable input](https://github.com/vltanh/phylogenetics-open-questions/pull/1948) allows the input to omit comparisons that hold in a realizing graph. A hardness proof for sparse input alone would leave open the possibility that additional comparisons in a full order allow smaller representatives. The top-column extraction and the forced comparisons apply to every subset of the constructed full order.

## Hardness inputs

[Mohar, Theorem 4.1(a)](https://www.sfu.ca/~mohar/Reprints/2001/BM01_JCT82_Mohar_ApexGraphs.pdf) proves hardness of minimum vertex cover even for 2-connected cubic planar graphs. [Alimonti and Kann](https://doi.org/10.1016/S0304-3975(98)00158-3), Section 3, prove APX-completeness for maximum degree three and explicitly extend vertex cover to cubic graphs on page 129. The reduction in this package takes nonempty simple graphs with each degree exactly three. Ordering the neighbors is an arbitrary polynomial-time choice.
