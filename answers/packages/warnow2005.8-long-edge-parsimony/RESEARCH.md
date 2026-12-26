# Source and scope

The question [warnow2005.8](../../../questions/warnow2005.8.json) refers to §1.8, p. 1-21 of Tandy Warnow's [author manuscript](https://www.cs.utexas.edu/~tandy/dcm-chapter.pdf#page=21), published as [Large-scale Phylogenetic Analysis](https://doi.org/10.1201/9781420036275.ch21). Warnow distinguishes the cost of exhaustive topology search from the problem of long underlying branches. The disk covering discussion addresses the former. The present results concern distances in observed and optimal reconstructed signed orders. They make no assumption about an unobserved history of rearrangements.

## Rearrangement distances

- [Bryant (1998), §§2.1 and 3](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2020winter/cg/b1998.pdf) gives the signed circular adjacency convention and hardness of the breakpoint median. [Caprara (2003)](https://doi.org/10.1287/ijoc.15.1.93.15155) studies the reversal median.
- [Kováč (2014), Theorem 5 and §5.1](https://arxiv.org/abs/1112.2172) treats the general multichromosomal breakpoint model. The construction uses a quartet. Here the domain is a single signed circle and the padding transformation preserves the rankings of all topologies.
- [Gramm and Niedermeier (2002)](https://doi.org/10.1093/bioinformatics/18.suppl_2.S128) give an exact breakpoint median algorithm parameterized by score and use a heuristic for the tree. [Wang and Warnow (2006)](https://doi.org/10.1137/S0097539701397229) analyze estimates of underlying pairwise event counts.
- [Fixed-topology guarded characters](https://github.com/vltanh/phylogenetics-open-questions/pull/1683) use the same incidence lower bound for the inversion score. In the present construction the layout transfers both parsimony objectives on every topology. Separate padding and graft constructions impose explicit distance promises.

## Complexity and graph methods

[Graham and Foulds (1982), Theorem 4.5](https://mathweb.ucsd.edu/~ronspubs/82_10_phylogenies.pdf) gives hardness for Steiner trees in a binary hypercube. Corollary 4 transfers the objective by expanding edges into shortest paths and, conversely, attaching labelled tips and resolving the terminal tree.

[Misra et al. (RECOMB 2010)](https://www.cs.cmu.edu/~blelloch/papers/MBRS10.pdf) study weighted Buneman pruning in a more general character model. Here the binary case has a direct proof by taking a smallest minimum cut on each side away from a fixed leaf. [Dress et al. (2011), Theorem 5.1](https://arxiv.org/abs/1101.4927) identify the blocks and gates of the Buneman graph. The argument in Theorem 6 derives the weighted sum by projection and gluing at a common gate.

The algorithm assumes a supplied guarded layout and, in the padded breakpoint case, a supplied segment of the stated form. Large multiplicities can increase reconstructed distances without enlarging the components of the distinct-split incompatibility graph. The search bound still depends exponentially on component size. The reductions do not force long distances on every internal edge.
