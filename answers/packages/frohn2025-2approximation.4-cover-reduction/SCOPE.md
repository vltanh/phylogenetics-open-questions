# Verification of the softwired parsimony reductions

## Orchard networks

The [paper](docs/paper.pdf) identifies a switching with ordered port words and selected routes for the purposes of charging state changes. Reconstructing a switching from port states gives the reverse inequality. The Lean definitions model the words and routes explicitly. The realization by a directed network, cherry sequence, degree and timing checks, external gap theorem, running times and ETH padding are manuscript arguments.

* [Paths](lean/CoverTransfer/Paths.lean), [Recovery](lean/CoverTransfer/Recovery.lean) and [Layers](lean/CoverTransfer/Layers.lean) give the endpoint bounds, arbitrary-rank cover decoder and repetition argument.
* [Colour](lean/CoverTransfer/Colour.lean) verifies the encoding of clauses, signed literals and anchor. [Linear](lean/CoverTransfer/Linear.lean) charges monochromatic edges to disjoint route costs and degree-weighted changes.
* [Optimum](lean/CoverTransfer/Optimum.lean) optimizes the routes at given ordered port labels. [Boundary](lean/CoverTransfer/Boundary.lean) connects the decision threshold to satisfiability, proves the linear gap in the ordered model under the incidence and colouring hypotheses, and proves the numerical approximation bounds under the stated lifting and projection conditions.

The [Challenge](lean/palomar/CoverTransfer/Challenge.lean) imports definitions and contains placeholders for comparison. The [Solution](lean/palomar/CoverTransfer/Solution.lean) imports the proofs. The axiom audit checks the library and Solution.

## Fixed approximation factors on tree-child networks

The graph construction uses a private path at every vertex and a selectable route for each of two copies of an edge. Both ends of a private path have state zero. A path supporting a state-one attachment pays at least two changes. Every uncovered edge has two disjoint routes from state zero to its fixed state-one leaves, contributing at least two changes. Adding an endpoint of each uncovered edge completes a vertex cover whose size is at most half the switching's score. Conversely, a cover permits a switching with cost at most twice its size. The graph case produces rooted binary temporal normal networks. [Network construction and switching proof](README.md)

An approximation algorithm for the constructed network therefore transfers its factor to vertex cover. The manuscript decodes a switching using the locations of public leaves relative to the lowest common ancestors of the private leaf pairs. Lean verifies the finite cover recovery, score bound, exact optimum from the charging inequalities, transfer of the factor and a fixed gap parameter. The graph realization, decoding and complexity reduction are manuscript proofs. The exact executable compares the network optima against brute-force covers on finite instances. [Lean proof](lean/CoverTransfer/Main.lean) · [Executable comparison](verify.py)

Khot and Regev give the fixed-factor vertex-cover obstruction under Unique Games. The September 2026 vertex-cover preprint states a deterministic NP-hard gap for every fixed factor below two. The transfer verifies the applicability of that source theorem and treats its proof as a separate premise. The constant-factor statement leaves open approximation guarantees that approach two with input size. [Published conditional theorem](https://doi.org/10.1016/j.jcss.2007.06.019) · [Vertex-cover preprint, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Factor-Two-Hardness-Threshold-for-Vertex-Cover-September-23-2026/paper.pdf)
