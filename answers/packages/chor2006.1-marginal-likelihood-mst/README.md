# A two-approximation for phylogenetic maximum log likelihood

This draft answers [chor2006.1](../../../questions/chor2006.1.json). It gives a deterministic polynomial-time \(2(1-1/m)\)-approximation on \(m\ge2\) taxa for Chor and Tuller's binary common-mechanism model. The guarantee is relative to the optimum over both topologies and shared edge probabilities, with ancestral states summed out. It holds with the root probability removed, as in their approximation question, and for ordinary negative log likelihood. The proof also applies to the \(r\)-state symmetric model.

The algorithm fits an entropy-weighted minimum spanning tree and converts it to a binary phylogeny using zero-probability edges. A cyclic leaf order on any comparator visits every tree edge twice. Finner's product-space inequality bounds the full marginal likelihood from the probabilities of the consecutive-leaf constraints. The factor is sharp for the algorithm on the modified objective. Elias and Tuller previously used a most-likely spanning tree for the joint ancestral assignment objective.

- [Manuscript TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- `python checks/solver.py alignment.json` fits and returns an exact rational tree. The input JSON has `rows` as arrays of integer sequences. Optional `states` gives the alphabet size, and optional `counts` gives one nonnegative integer multiplicity per column.
- `python checks/verify.py` checks exact marginal probabilities and approximation inequalities against 7,857 comparator alignments in two and three states. It also verifies the explicit sharpness family's fitted likelihood.
- `python checks/sync_palomar.py` checks the draft Challenge and Solution signatures.
- `python checks/package.py` verifies the [standalone Palomar source archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256).

[Model.lean](lean/LikelihoodMST/Model.lean) defines the marginalized tree probability, fitted edge costs and spanning-tree objectives. [Results.lean](lean/LikelihoodMST/Results.lean) states the read-two inequality, comparator bound, binary lift with approximation guarantee, and modified-loss sharpness. It takes an integer-key minimum spanning tree as algorithm output. The polynomial Prim implementation and strict-interior smoothing are described in the manuscript. Four Lean proof bodies are unfinished. Lean compilation and Comparator are deferred.

Benny Chor and Tamir Tuller posed the question. Isaac Elias and Tamir Tuller introduced the related spanning-tree method for the joint ancestral objective. Helmut Finner proved the underlying product-space inequality. The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed the marginal-likelihood comparison and the sharp example, and prepared the manuscript, Lean draft and exact checks for Formal Phylogenetics.
