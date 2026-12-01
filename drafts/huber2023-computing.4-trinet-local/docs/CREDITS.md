# Primary sources and repository reuse

- Huber, Moulton and Spillner ask the question in Section 6, p. 560. Definition 2 and Figure 4 fix the compressed equivalence-class convention, Theorems 6 and 12 identify its set-pair representation, and Lemma 21 gives the size bound. [Article](https://doi.org/10.7155/jgaa.00633)
- Bryant defines the local consensus in Section 2.3.1, p. 8 of the manuscript, by applying BUILD to the intersection of all resolved input triplets. [Chapter](https://doi.org/10.1090/dimacs/061/11)
- Aho, Sagiv, Szymanski and Ullman give the rooted-triplet compatibility and construction algorithm underlying that tree definition. [Article](https://doi.org/10.1137/0210030)
- Huber and Moulton, Definition 3.1, specify stable-ancestor restriction. Lemma 3.2 and Figure 2 give the small trinet alphabet; Theorems 6.3 and 7.3 give uniqueness and polynomial dense reconstruction. [Article](https://doi.org/10.1007/s00453-012-9659-x)
- Jansson and Sung distinguish MinILC from BUILD and give its NP-hardness in Theorem 20; their inputs are trees on one common leaf set. [Article](https://doi.org/10.4230/LIPIcs.MFCS.2016.53)
- The exact small-instance oracle reuses the NC predicates and quadratic network decoder bundled with the earlier greedy/loose consensus package. That package operates on observed set pairs. This package uses induced trinets and a different objective. [Earlier package](https://github.com/vltanh/phylogenetics-open-questions/tree/c728bfb431828ba5ca17ab25d886a71bc3bbda45)

The original paper, its cited tree and network literature, subsequent trinet reconstruction and local-consensus sources, repository tree and all-state PR index were reviewed. The root-partition and binet inheritance algorithm, the two network consensus rules and their properties are the mathematical contributions of this draft.
