# Species-tree reconstruction by combined-loss parsimony at hard polytomies

Vernot, Stolzer, Goldman and Durand asked whether their combined-loss model could reconstruct a species tree from binary gene trees. The draft expresses their exact loss score as a sum over species child partitions. The resulting dynamic program returns a minimum-loss species tree and counts ties, with optional allowed clades, required clades and a degree bound. A hard star is optimal for complete gene families, even with repeated species labels. Two incomplete gene families already give a strict example favoring resolution.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Draft theorem statements](lean/LossSpecies/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 checks/solve.py checks/example.json` for an inference example, or `python3 -B checks/verify.py` for the synthetic checks. Input is a JSON object with `taxa` and `gene_trees`. A gene leaf is its species label and a gene fork is a list of two subtrees. Species labels can repeat among gene leaves. Optional fields `allowed_clades` and `required_clades` are lists of species sets, and `max_degree` bounds species outdegree. Singletons and the full species set are always available as candidate clades. Infeasibility produces a null score and tree with zero count.

The scorer credits the fixed-tree PCC compression from `vernot2008.2`. This package addresses the new problem of optimizing the species topology. Its draft Lean encodes exact scores and loss histories and states eight targets with explicit unfinished proofs. Lean and Comparator compilation were deferred.
