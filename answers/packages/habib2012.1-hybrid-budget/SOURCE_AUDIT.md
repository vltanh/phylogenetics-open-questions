# Source audit

[Michel Habib and Thu-Hien To, Constructing a minimum phylogenetic network from a dense triplet set](https://doi.org/10.1142/S0219720012500138), *Journal of Bioinformatics and Computational Biology* 10(5), article 1250013 (2012).

## Objective

| Primary source | Interpretation in the [paper](docs/paper.pdf) |
| --- | --- |
| Section 2, Definition 1, p. 1250013-3 | Rooted binary DAGs with distinct labelled leaves, tree vertices and hybrids. A labelled singleton is admitted as the base case for restrictions. |
| Section 2, Definitions 2 and 3, p. 1250013-4 | The level bound applies to each undirected block. The triplet written $x\mid yz$ in the source is $yz\mid x$ here. A subdivision may be chosen separately for each required triplet. |
| Section 2, Lemma 1, p. 1250013-5 | Decomposition by highest cut-arcs requires all demands projected onto distinct parts. Theorem 5 uses an analogous projection at a single bridge. Restricting to one label for the part can lose a required projection if that label does not dominate the part. |
| Sections 2.1 and 2.2, Definitions 4 and 5 | The SN condition concerns triples with two taxa inside a set. A split SN-set has each child in the highest-block partition. A bound on the number of split sets need not bound the number of ancestors above them. |
| Section 5, Theorem 2 and Corollary 1, pp. 1250013-27–28 | At fixed cap $k$, minimize the sum of hybrids over all blocks. The time bound $O(\lvert T\rvert^{k+1}n^{\lfloor4k/3\rfloor+1})$ has a parameter-dependent exponent. Running the algorithm over successive caps gives the variant minimizing level first. |
| Section 6, p. 1250013-29 | The [catalogue question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/habib2012.1.json) asks about fixed-parameter tractability in the level alone. Theorem 8 uses the number of residual taxa. Proposition 11 separates these parameters. |

Section 2 uses the word “minimal” in its informal description of a block. The abstract identifies level with the maximum hybrid count in a biconnected component, and the decomposition by cut-arcs uses maximal components. In the subcubic binary model, different nontrivial blocks cannot meet at one vertex, which would have degree at least four. Removing bridges therefore yields these blocks together with isolated vertices. Each hybrid is on an undirected cycle. The formal level test uses the components after bridge deletion. The [proof map](docs/FORMALIZATION.md) describes the scope of the graph conventions and the proof of cost bounds.

## Prior results and scope

* [Van Iersel, Kelk and Mnich, §3, Propositions 1 and 2](https://arxiv.org/pdf/0712.2932#page=5) give a network displaying every triplet and the sharp level lower bound for the table of all resolutions. Lemma 4 and Theorem 6 formalize these bounds. Theorem 5 uses the universal construction separately on subproblems to bound the total at each feasible fixed cap.
* [Aho, Sagiv, Szymanski and Ullman](https://doi.org/10.1137/0210030) give the rooted tree compatibility procedure used in preprocessing. The graph search does not require density once the reduced profile is specified.
* [Van Iersel and Kelk, Constructing the simplest possible phylogenetic network from triplets](https://doi.org/10.1007/s00453-009-9333-0) treat fixed-level optimization and distinguish exact reflection. [When two trees go to war](https://doi.org/10.1016/j.jtbi.2010.10.032) establishes hardness results on dense triplet unions. The unrestricted reductions leave open the parameterized complexity in the level.
* [Catalogue PR 678](https://github.com/vltanh/phylogenetics-open-questions/pull/678) studies domination for minimum level. Theorem 2 preserves total budgets when the removed set has a tree witness. [Catalogue PR 1304](https://github.com/vltanh/phylogenetics-open-questions/pull/1304) studies minimum-level factorization for full triplet profiles. Theorem 12 gives reflective tables on which independent solutions miss the minimum total for containment. Forcing a single switching for all demands of an entire input tree would change this objective.
