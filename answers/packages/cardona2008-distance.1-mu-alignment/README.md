# Path-multiplicity alignments for tree-sibling networks

This package gives an optimal partial alignment for any two semi-binary tree-sibling time-consistent phylogenetic networks on the same labelled taxa. Roots and corresponding leaves are matched. Each unmatched vertex costs a positive integer gap $g$. A matched pair costs the Manhattan distance of its path-multiplicity vectors, capped at $2g$. The optimum is a genuine metric on the stated network class. At zero distance the algorithm uses the source's reversible reductions to return a graph isomorphism. [Original question, Section 7, p. 1488](https://doi.org/10.1093/bioinformatics/btn231)

The [paper](docs/paper.pdf) ([TeX](docs/paper.tex)) gives the alignment theorem and a graph overlay that marks arcs shared by both inputs or belonging to one input only. Both input graphs and their labels can be recovered from these occurrence marks. The illustration uses the original paper's four-taxon network with a tree vertex whose two children are hybrid. It compares it with a tree at score 8 for gap $g=2$.

The earlier one-sided Manhattan matching and BioPerl viewer are credited. Both address the tree-child class. This package extends the alignment to the source's full semi-binary tree-sibling time-consistent class and charges for gaps on either side. The general capped assignment construction has a precedent in the GOSPA metric. [Earlier algorithm, Section 6](https://doi.org/10.1109/TCBB.2007.70270), [BioPerl visualizer](https://doi.org/10.1186/1471-2105-9-175), [Capped assignment, Proposition 1](https://doi.org/10.23919/ICIF.2017.8009645)

## Usage

The [Python implementation](implementation/align.py) accepts arcs and a mapping from sink vertices to taxon labels. Call the align function to obtain the score and a partial bijection, overlay for the input occurrence flags, and overlay_dot for a Graphviz drawing. The implementation has no third-party Python dependencies.

From the package directory, emit the example drawing description with

    python implementation/example.py

With Graphviz installed, render it with

    python implementation/example.py | dot -Tpdf -o example.pdf

The paper includes a drawing of the same comparison. Run the finite benchmark with

    python checks/verify.py

The benchmark checks 120 assignment matrices against exhaustive perfect assignments, compares 2,577 network pairs against exhaustive partial matchings, checks 73,365 triangle inequalities and verifies recovery of the component graphs from the overlay. It includes renamed networks with zero score and source reductions that involve hybrids. [Check output](checks/results.json)

## Lean and Palomar

[Draft.lean](lean/MuAlignment/Draft.lean) defines the exact network class, path counts, partial matching, cap, and gap objective. Five proofs remain unfinished, including the cited $\mu$-separation theorem. The [Palomar source archive](palomar-source.tar.gz) includes the pinned standalone [Challenge](lean/palomar/MuAlignment/Challenge.lean), [Solution](lean/palomar/MuAlignment/Solution.lean), [Comparator](lean/palomar/MuAlignment/comparator.json), and [metadata](lean/palomar/MuAlignment/formalization.yaml). Lean compilation, kernel verification, and Comparator execution are deferred.

Gabriel Cardona, Mercè Llabrés, Francesc Rosselló, and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs, implementation, checks, and Lean draft.
