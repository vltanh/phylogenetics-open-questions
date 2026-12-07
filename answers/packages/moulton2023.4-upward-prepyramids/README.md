# Non-upward-planar prepyramids

A prepyramid Hasse network can fail upward planarity on five taxa and ordinary planarity on six. Both thresholds are sharp. The manuscript classifies the five-taxon failures, constructs complete bipartite subgraphs in interval cover graphs, and gives linear bounds on worst-case treewidth and pathwidth. [Manuscript](docs/paper.pdf)

Lean verifies the actual Hasse covers of the five-taxon obstruction, the six-taxon biclique, the general complete bipartite construction, and the interval-cover inequality used in the pathwidth bound. The drawing and topology arguments and the complete small classification are proved in the manuscript and supported by the exact checker. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

Run `python checks/sweep.py` to check the upward drawing sequences, spherical rotations, interval sweep and biclique witnesses.
