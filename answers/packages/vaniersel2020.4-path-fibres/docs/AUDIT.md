# Source bridge and checks

The original uses an **upper bound** on the cycle rank of each blob. A network may have bridges with a leaf-empty shore. The first convention is on p. 5 and the second in the paragraph after Definition 2.1 on p. 4. Lemma 3.2 exhibits higher-level nonidentifiability, and Section 6, p. 28, asks for a characterization, separately for complete multisets and shortest distances. The attached one-port cap has rank three. Serial diamonds are joined by bridges and each has rank two. This construction respects the original upper bound. For the optional exact-level class the manuscript uses a prism cap of rank k. An imposed edge-visibility condition gives a different full-multiset criterion, as in Corollary 3. [Original article](https://doi.org/10.1016/j.aam.2020.102075)

Huber et al., Section 3, Theorem 1, supply a sufficient shortest-distance condition in terms of occupied generator sides. The later reduced alt-path criterion is for level two. PR #680 constructs networks supporting selected distances, so its accepted cores still require an exact shortest-distance or multiplicity check here. The two tasks have different outputs. Luks’s bounded-valence isomorphism theorem provides the polynomial verification step for label-preserving nonisomorphism. [Huber et al.](https://doi.org/10.1016/j.dam.2021.09.026) · [Selected-path predecessor](https://github.com/vltanh/phylogenetics-open-questions/pull/680) · [Luks, JCSS 25, pp. 42–65](https://doi.org/10.1016/0022-0000(82)90009-5)

## Statements

Finite vertex sets and an injective taxon map encode graphs. The degree and level predicates check all vertices and induced biconnected subsets. Edges within a subset are counted once. A simple path of length d is an injection of d+1 successive positions with the correct endpoints and consecutive edges. Thus counting such injections records the multiplicity of each oriented leaf-to-leaf route once, with the lower indexed label taken as start. The data type constrains entries in the strict upper triangle. Unbounded graph order is equivalent to infinitely many isomorphism classes because there are finitely many labelled finite graphs at each bounded order.

The bounded-graph equivalent of the quotient construction is proved immediately after Theorem 1. Each qualifying saturated graph is a realization, and any qualifying unsaturated graph can be extended invisibly. This justifies using all bounded subcubic graphs in the draft statement. Graph path gluing, polynomial delay, the Luks reduction and time complexity are manuscript arguments. The small Python implementation uses exhaustive canonization and does not implement Luks’s algorithm.

| Source | Draft declaration |
|---|---|
| Theorem 1, infinite test | infinite_iff |
| Theorem 1, exact finite fibre | finite_fibre |
| Exact-level version of Theorem 1 | exact_infinite_iff |
| Corollary 2, bounded competitor | small_competitor |
| Corollary 3, invisible edge | removable_edge |
| Corollary 3, full-path visibility | visible_bound |

There are six unfinished library proofs and six deliberate Challenge placeholders. Solution delegates to Results. No Lean build, axiom audit, comparator execution, registry validation run on a compiled project, or registry submission was performed.

## Executed checks

Python checked 66 fibre classifications including unique, unrealizable and infinite inputs, and both upper-bound and exact-level comparisons. Twelve capped literal graphs passed binary degree, rank-three, exact shortest distance and complete simple-path-multiset checks. PDFLaTeX rendered the TeX twice, the PDF page count and extracted text were checked, and the Palomar source layout, metadata and theorem headers were inspected. The source-level tests are finite checks.
