# Literature screen and source reuse

Screened on 29 November 2026. The repository screen found no earlier attempt at `hendy2003.3` among the 251 PRs inspected by the parent agent. External searches and direct primary-source reads were used to avoid presenting existing interval optimization as new.

## Original question

Michael D. Hendy and Barbara R. Holland, “Upper bounds on maximum likelihood for phylogenetic trees,” *Bioinformatics* 19(Suppl. 2) (2003), ii66–ii72. [DOI](https://doi.org/10.1093/bioinformatics/btg1062). [Readable full text](https://www.academia.edu/11516029/Upper_bounds_on_maximum_likelihood_for_phylogenetic_trees).

Page ii72 proposes iterative cherry removal to bound larger clock trees and then incorporation into a general branch-and-bound method. The tight original theorem assumes the binary homogeneous molecular clock; removing that clock is discussed separately. The current result retains those assumptions and adds JC using the companion bound.

## Earlier rigorous likelihood optimization

Raazesh Sainudiin, “Enclosing the Maximum Likelihood of the Simplest DNA Model Evolving on Fixed Topologies: Towards a Rigorous Framework for Phylogenetic Inference,” Cornell Biometrics Unit Technical Report BU-1653-M. The report is undated; the repository estimates 2004. [Record](https://hdl.handle.net/1813/32255). [Full text](https://ecommons.cornell.edu/server/api/core/bitstreams/d34f29ed-1c38-4ea4-9d14-575baed18328/content).

The report already constructs interval extensions of recursive likelihood, adapts global interval optimization, and rigorously encloses fixed-topology optima within compact branch-length regions. It explicitly discusses larger trees and includes small-tree applications. Generic interval ML optimization is therefore prior work.

Raazesh Sainudiin and Ruriko Yoshida, “Applications of Interval Methods to Phylogenetics,” Chapter 20 in L. Pachter and B. Sturmfels (eds.), *Algebraic Statistics for Computational Biology*, Cambridge University Press, **2005**, pp. 359–374. [DOI](https://doi.org/10.1017/CBO9780511610684.024). [Publisher summary](https://www.cambridge.org/core/books/abs/algebraic-statistics-for-computational-biology/applications-of-interval-methods-to-phylogenetics/CF3720FFD0B1A55329A634EB58EA45DB).

The publisher confirms interval likelihood recursion and global enclosure of ML values and branch parameters, with JC examples and a general method. The online date is 2010; the print publication is 2005.

## Contribution being claimed

The package gives the requested clock-search integration: projected cherry bounds prune whole induced-topology completion classes; ranked height-increment cubes include the full clock closure without an imposed length cap; positive rational midpoint incumbents, interval bounds and an explicit modulus give finite absolute or relative objective certificates.

No novelty claim is made for Markov pruning, stationarity, projection inequalities, exponentiating time increments, interval arithmetic, generic branch-and-bound, dyadic approximation, compact maxima, or elementary two-leaf likelihood optimization. The screen cannot rule out all independent or related work and is not a priority proof.

## Reused repository work

- [`hendy2003.4`, PR 231](https://github.com/vltanh/phylogenetics-open-questions/pull/231): the eight `lean/CherryBounds/*.lean` files and `checks/cherry_bound.py` are included unchanged. They supply the prior cherry theorem, its CFN/JC specializations and rational recursive bound.
- [`dinh2016.1`, PR 219](https://github.com/vltanh/phylogenetics-open-questions/pull/219): `lean/ClockSearch/Defs.lean` adapts the fixed-positive-stationary equal-input definitions from `lean/UnboundedEdges/Defs.lean`; `Pruning.lean` adapts the basic averaging, refresh, pruning and edge-count proofs from `UnboundedEdges/Model.lean`, with a namespace change and irrelevant later lemmas omitted.
- Lean 4 and Mathlib provide the foundational algebra, finite sums/products, topology and real analysis.

These are credited dependencies, not new results attributed to this question. The question directory is standalone; it imports no sibling directory.
