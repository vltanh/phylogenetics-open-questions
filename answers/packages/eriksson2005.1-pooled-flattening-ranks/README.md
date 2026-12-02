# Resolving pendant quartets from pooled flattening ranks

This package addresses [eriksson2005.1](../../../questions/eriksson2005.1.json). With a known scaffold and disjoint pendant four-taxon blocks, a rank measurement on a pool of blocks counts incorrect pilot pairings. The proof gives one SVD evaluation on an entirely correct pilot and a finite-sample recovery guarantee under a singular-value gap. The comparison concerns numbers of evaluations. Recovering an unknown scaffold and total runtime superiority remain outside scope.

- [Research draft in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Decoder and compact feature counts](checks/pooled.py). The decoder accepts a rank oracle. To use an alignment, give its sites in the known block and taxon order, divide the output of the compact count routine by the number of sites, and pass the singular values and a positive threshold to the rank routine. A detected invalid rank, count or threshold tie raises an unresolved result.
- [Exact verification](checks/verify.py). Run with Python 3.10 or later and the standard library. The checks compare rational matrices computed from positive nonsingular Markov trees, test arbitrary two-block marginal split queries, and exhaust small decoder trajectories.
- [Draft theorem map](docs/theorem-map.tsv) and [standalone Palomar source archive](palomar-source.zip). Four Lean proofs are unfinished. Lean and Comparator compilation were deferred. The draft includes the concrete pooled rank theorem, the decoder, the split-bit lower bound and the deterministic spectral threshold lemma. The probabilistic limit, adaptive union bound, finite-panel cap and literal one-shared-edge observation remain in the manuscript.

Nicholas Eriksson posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the proof and draft artifacts. A separate Codex agent checked the mathematical argument.
