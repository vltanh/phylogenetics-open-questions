# Ranked tree-child paths between binary ranked trees

**Partial for moulton2025.2.** On arbitrary tree endpoints the network distance is between one quarter of the ordinary ranked NNI distance and the full tree distance. The distances agree when the ordinary distance is at most two above the number of differing ranks. They agree for every pair through seven taxa. General equality for eight or more taxa remains open.

The paper also addresses moulton2025.1. The exact network distance threshold test is fixed-parameter tractable in the allowed excess above the Hamming lower bound on arbitrary ranked tree-child network endpoints. The included solver returns a shortest witness if the threshold is satisfied. The unrestricted polynomial-time question remains open.

## Literature and earlier work

Moulton and Spillner, Theorem 3.2, encode the networks by maximal chains. Corollary 4.3 gives one direction of the distance comparison. Section 7, p. 19, asks for discrete equality and polynomial-time network distance. Their Corollary 6.2 proves equality for the continuous orthant metric. Collienne and Gavryushkin, Theorem 1, give the polynomial-time FindPath algorithm for ordinary ranked trees. The new comparison and excess algorithm concern the discrete network graph. Repository question directories and all-state PR searches for the question identifiers, ranked nearest-neighbor interchanges, and ranked tree-child networks showed no duplicate solution. The [paper](docs/paper.pdf) supplies the primary references and proof.

## Exact finite checks

The two seven-taxon logs collectively cover source indices 0 through 60. The full chamber graph contains 40,824,000 network chains and 56,700 labelled tree targets. The runs found no shorter ambient path. Sources are complete up to taxon relabelling, and each BFS includes every potential shortcut up to one below the maximum tree distance. The Python checker independently verified all pairs through six taxa. All 11,664 ordered four-taxon network pairs passed the excess solver, checking valid shortest witnesses and one-below-optimum rejection. A separate constraint enumeration over 45 covers rules out a global monotone rankwise retraction in four search nodes. An independent enumeration checked 3,120 distinct rank-four projected alternatives and found maximum stretch four.

From this directory run the following commands. The full seven-taxon C++ audit uses several gigabytes of memory. Its final two arguments select a half-open range of unlabelled ranked source indices.

    python checks/surplus.py
    python checks/retraction.py
    python checks/projection.py
    python checks/full_graph.py 6
    c++ -O3 -std=c++20 checks/finite_graph.cpp -o /path/to/disk/ranked-graph
    /path/to/disk/ranked-graph 7 7 0 61

To solve an instance, import shortest_within from checks/surplus.py. A cluster is a nonzero integer taxon bit mask. A layer is its sorted tuple of cluster masks. Each endpoint is the tuple of all layers from the singleton partition to the full block. The third argument is the allowed excess. The result is a list of chains in a shortest path, or None when the true distance exceeds the threshold.

## Draft formalization

[TeX](docs/paper.tex), [PDF](docs/paper.pdf), [definitions](lean/RankedDistance/Defs.lean), and [theorem statements](lean/RankedDistance/Results.lean) are included. Seven library proofs and seven corresponding challenge proofs are unfinished. Solution wrappers point to the library statements. The time bound, detailed combinatorial projection-stretch example, and finite computations are covered in the paper and code. Lean compilation, kernel replay and external Palomar submission are pending.

The PDF build, source checks, Palomar metadata and comparator alignment, schema validation and shared-definition synchronization ran. The finite computations use independent executable models and do not certify the unfinished Lean proofs.
