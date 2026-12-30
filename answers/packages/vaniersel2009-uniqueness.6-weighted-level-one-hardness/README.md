# APX-completeness of level-one triplet consistency

Distinct unweighted MaxCL-1 is APX-complete. Each arc of a loopless digraph gives nine triplets, with optimum 8m plus the maximum acyclic subgraph size for m arcs. The image can be recognized under arbitrary relabelling. Its sharp approximation threshold under Unique Games is 17/18. On images of oriented graphs of maximum total degree three, a 107/108 approximation exists and exceeding 1625/1626 by a fixed amount is NP-hard.

This reduction covers binary level-one networks with arbitrarily many galls. On the restricted images an optimum uses one gall and each taxon except the global anchors occurs at most nine times. The threshold for unrestricted inputs and the dense case are separate questions.

[Original problem, §7](https://doi.org/10.1142/S0219720009004308) · [Paper](docs/paper.pdf) · [Lean proof map](docs/FORMALIZATION.md) · [Reproduction](VERIFICATION.md) · [Archive](submission.zip)

The [construction](checks/unweighted_reduction.py) takes a source graph. The [inverse](checks/recover.py) starts from the triplets alone. Its `oriented=True` option checks the degree-three restriction and runs the elementary two-thirds ordering algorithm. The stronger $107/108$ guarantee in the paper uses Newman's algorithm.
