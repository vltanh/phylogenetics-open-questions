# Sources and earlier attempts

## Formulation

Tandy Warnow's *Some combinatorial optimization problems in phylogenetics*, §7, manuscript pp. 32–33, asks for guaranteed accurate optimization without sequential taxon addition, citing parsimony and least squares in the setting of heterogeneous data and potentially inconsistent restrictions to smaller taxon sets. The exact text is recorded in the catalogue. [Bibliographic record](https://experts.illinois.edu/en/publications/some-combinatorial-optimization-problems-in-phylogenetics), [question](../../../../questions/warnow1999.10.json).

The paper proves an objective guarantee for complete dissimilarities, fixed strictly positive pair weights, and nonnegative edge lengths. Its generating-topology guarantee adds a weighted error bound against a true additive metric. The source's broader concerns about parsimony and nonadditive generating mechanisms remain open in this package.

## Primary literature

- Ahmed Abu Safia, *Phylogenetic inference by generalized least squares*, §1.7.2, pp. 19–20, gives the exact-search baseline. The least-squares branch and bound starts with three taxa and bounds completions by the residual as taxa are added. The draft's certificate starts with a tree on all the taxa and excludes all trees omitting a split. [Thesis](https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/QMM/TC-QMM-97881.pdf#page=32)
- David Bryant, *Optimal agreement supertrees*, Theorem 3 and §5, minimizes ordinary least squares over agreement supertrees of a bounded collection of supplied input trees. The agreement constraints are imposed by the input, while the draft certifies restrictions for the global objective on the full topology space. [Author copy](https://www.maths.otago.ac.nz/~dbryant/Papers/01AgreeSuper.pdf)
- Rachel Davidson and Seth Sullivant, *Distance-based phylogenetic methods around a polytomy*, §4.1, analyzes the linear spaces and ordinary least-squares geometry of resolutions of a single polytomy. The draft's weighted quartet calculations retain the inequality forced by a nonnegative internal branch. [Preprint](https://arxiv.org/abs/1307.5908)
- Radu Mihaescu and Lior Pachter, *Combinatorics of least squares trees*, equations (1)–(4), give the weighted fitting model and estimates for a prescribed topology. The draft uses a global objective over topologies. [Article](https://doi.org/10.1073/pnas.0802089105)
- Kevin Atteson, *The performance of neighbor-joining methods of phylogenetic reconstruction*, gives a maximum-norm topology recovery guarantee. Radu Mihaescu, Dan Levy and Lior Pachter, *Why neighbor-joining works*, Theorem 17, give topology recovery from quartet consistency and additivity conditions. The draft's recovery theorem also certifies a global weighted least-squares optimum. [Atteson](https://doi.org/10.1007/PL00008277), [Mihaescu, Levy and Pachter](https://arxiv.org/abs/cs/0602041)
- William H. E. Day, *Computational complexity of inferring phylogenies from dissimilarity matrices*, pp. 462–464, defines his additive tree decision problem with positive half-integer lengths. Its hardness theorem is for that model. [Article](https://doi.org/10.1007/BF02458863)
- David Fernández-Baca and Jens Lagergren, *A polynomial-time algorithm for near-perfect phylogeny*, Theorem 1, compute an optimal Hamming-parsimony phylogeny for fixed states per character and fixed penalty above perfection. This is a separate restricted parsimony answer. [Article](https://doi.org/10.1137/S0097539799350839)

## Repository and pulls

The catalogue search and the all-state pull search for the exact ID found no earlier answer to this record. Related OLS results address a crossing split in ordinary least squares, when imposing nonnegativity preserves the overall OLS optimum for metric inputs, and when sequential growth is insensitive to residual tolerances. See [yang1994-statistical.3, PR #65](https://github.com/vltanh/phylogenetics-open-questions/pull/65), [cavallisforza1967.12, PR #514](https://github.com/vltanh/phylogenetics-open-questions/pull/514), and [makarenkov1999.1, PR #966](https://github.com/vltanh/phylogenetics-open-questions/pull/966).
