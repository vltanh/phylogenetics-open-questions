# An exact consistency criterion for matrix representation with parsimony

The draft answers [steel2008.1](../../../questions/steel2008.1.json) for the independent exponential tree-error model of Steel and Rodrigo. For each rival, the generating tree's cumulative mean MRP score advantage divided by one plus the cumulative standard deviation must tend to infinity. The fixed taxon set, source subsets, and error parameters are deterministic. The criterion handles bounded or diverging variance and any prescribed tree metric.

For full Robinson–Foulds error, split refinements give a formula for the first two score contrast moments. In six-taxon caterpillar consensus the exact threshold is approximately 0.20007. At equality, the probability that truth is the unique MRP optimum tends to one half. Three-cherry truth and the quartet and five-taxon cases are consistent for every positive fixed parameter. The manuscript also gives the heterogeneous schedule criteria. The [steel2008.2 package](../steel2008.2-mrp-rf-no-uniform-threshold/README.md) treats thresholds uniform in taxon count.

- [Manuscript TeX](docs/paper.tex), [PDF](docs/paper.pdf), and [primary sources](docs/SOURCES.md).
- `python checks/verify.py` reproduces the coefficient comparisons, normalizer and moments, refinement-count identities, and rational bounds for the threshold root.
- `python checks/independent.py` reproduces the finite score and moment comparisons by edge subdivision and exhaustive internal-state assignments.
- [Lean scope and verification](docs/FORMALIZATION.md).
- `python checks/package.py` verifies the [standalone source archive](submission/palomar-source.zip) and its [SHA-256](submission/palomar-source.sha256) from the checkout.

Mike Steel and Allen Rodrigo formulated the question and supplied the exponential model and original inconsistency argument. The-Anh Vu-Le directs the catalogue research.
