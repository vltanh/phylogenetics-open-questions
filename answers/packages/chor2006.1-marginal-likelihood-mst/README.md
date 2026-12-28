# A two-approximation for phylogenetic maximum log likelihood

A minimum spanning tree with clipped Hamming keys gives a deterministic $2(1-1/m)$ approximation on $m$ taxa in the symmetric common-mechanism model. The algorithm returns a binary tree with fitted rational edge probabilities and optimizes the likelihood summed over ancestral states. The factor applies with and without the uniform-root term. The singleton-column example is sharp for this construction with the uniform-root term removed.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact solver](checks/solver.py), [reference checks](checks/verify.py), and [independent finite checks](checks/verify_independent.py)
- [Lean proof](lean/LikelihoodMST/Results.lean) and [Comparator manifest](lean/palomar/LikelihoodMST/comparator.json)
- [Standalone source archive](submission/palomar-source.zip) and [checksum](submission/palomar-source.sha256)

Lean verifies the finite read-two product inequality, the logarithmic cyclic loss bound, the heaviest-edge deletion bound, and the factor for both losses given the cyclic comparison and a path cost bound. It also verifies the likelihood sum when identity edges force a unique compatible assignment. The construction of the cyclic leaf comparison, the fitted spanning-tree realization, and the sharpness limit are manuscript arguments.

Benny Chor and Tamir Tuller posed the question. Helmut Finner proved the product-space inequality. The-Anh Vu-Le directed the research. [Original question](https://doi.org/10.1145/1183907.1183909) · [Steiner-based preprint approximation](https://arxiv.org/abs/2611.15784v1)
