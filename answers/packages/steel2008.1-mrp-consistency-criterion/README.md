# An exact consistency criterion for matrix representation with parsimony

This draft answers [steel2008.1](../../../questions/steel2008.1.json) for the independent exponential tree-error model of Steel and Rodrigo, Equation (1) and the remarks after Theorem 4. For each rival, the generating tree's cumulative mean MRP score advantage divided by one plus the cumulative standard deviation must tend to infinity. The criterion applies on a fixed finite taxon set with an arbitrary tree metric, deterministic source subsets, and heterogeneous finite error parameters. It handles both bounded and diverging variance. The source covering property is sufficient to ensure every rival is distinguished infinitely often.

For ordinary full Robinson–Foulds error, the manuscript gives a split-refinement algorithm for the first and second contrast moments. In six-taxon caterpillar consensus, the exact threshold is \(\beta_*\approx0.20007\). At equality, the probability of the true tree being the unique MRP optimum tends to one half. Three-cherry truth and the four- and five-taxon cases are consistent at every positive fixed parameter. The same cases admit explicit criteria for heterogeneous parameter schedules. The taxon-uniform threshold question has a separate [steel2008.2 package](../steel2008.2-mrp-rf-no-uniform-threshold/README.md).

- [Manuscript TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- `python checks/verify.py` reproduces the exact finite coefficient tests, six-taxon normalizers and moment numerators, refinement-count identities, and a rational bracket for the threshold root.
- `python checks/sync_palomar.py` checks the draft Challenge and Solution signatures.
- `python checks/package.py` verifies the [standalone Palomar source package](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256).

[Model.lean](lean/MRPPhase/Model.lean) represents unrooted fully resolved trees by maximal compatible split families and implements the corresponding parsimony and finite exponential product laws. [Results.lean](lean/MRPPhase/Results.lean) states the criterion, the Gaussian limit, the RF refinement identity, and the fixed and heterogeneous phases. The rooted outgroup interpretation, the polynomial-time refinement product and overall moment-computation bound are described in the manuscript. The nine Lean library proofs are unfinished. Lean compilation and Comparator are deferred.

Mike Steel and Allen Rodrigo formulated the question and supplied the exponential model and original inconsistency argument. The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed the criterion, finite phase classification, exact checks, manuscript and Lean draft for Formal Phylogenetics.
