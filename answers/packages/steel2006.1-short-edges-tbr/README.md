# Equal short edges and tree bisection and reconnection

**Partial for steel2006.1.** At every fixed flip probability in (0, 1/400000], the generating unrooted binary tree beats every distinct one-TBR rival by at least p/2 in expected one-site parsimony score, independently of taxon count. The two reconnection points may be arbitrarily far from the original cut. With m independent sites, the chance of any tie or loss against this whole neighbourhood is at most (2n)³ exp(−mp/40). For any fixed ratio K of the largest to smallest edge probability, Theorem 2 also gives a uniform comparison on sufficiently short unequal edges. Global optimality over trees requiring multiple TBR moves remains open. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

Steel and Penny ask for equal edge substitution probabilities, binary characters, every fully resolved topology and any number of leaves. Steel's PC2 separately asks for a finite-sample bound and permits unequal edges. The 2011 Indiana REU report leaves probabilistic peeling unfinished. Earlier project PR 703 proves uniform consistency against NNI with a larger permitted edge bound. [Steel and Penny, p. 178](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/max_pass.pdf#page=16) · [Steel, PC2](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf#page=3) · [Robinson and Housworth, pp. 135–136](https://math.indiana.edu/documents/reu/reubook2011.pdf) · [PR 703](https://github.com/vltanh/phylogenetics-open-questions/pull/703)

## Reproduction

Run the standalone Python check from the package root.

~~~sh
python checks/enumerate.py
~~~

It enumerates every unrooted binary topology on 4–6 leaves, computes parsimony by minimizing over all assignments and sums exact CFN weights over those assignments. All 3,696 ordered one-TBR comparisons pass the pointwise and expected gap checks, including 3,000 beyond NNI. The script also evaluates the two universal inequalities at the endpoint p=1/400000; the manuscript gives their proof for the full interval. Tectonic built the four-page PDF and Poppler parsed it.

The draft encodes unrooted binary trees by finite graphs with n labelled leaves. A TBR changes the attachment points of two otherwise identical components. In Lean this means the binary trees have different split sets and share a split whose restricted component splits agree on each side. The equivalence follows by cutting both at that split, suppressing degree-two vertices, and identifying each unrooted component by its leaf splits. This formulation covers singleton components. Four targets state the unit score difference, the positive expected CFN gap and the probability bound for a tie or loss against any TBR rival. The fourth target gives the class bound for unequal rates. All four Solution proofs are unfinished. Lean compilation, axiom auditing, comparator execution and registry submission are deferred. [Model](lean/ShortTBR/Model.lean) · [Challenge](lean/palomar/ShortTBR/Challenge.lean) · [Solution](lean/palomar/ShortTBR/Solution.lean) · [Palomar metadata](lean/palomar/ShortTBR/formalization.yaml)
