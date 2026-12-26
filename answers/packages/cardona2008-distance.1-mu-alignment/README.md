# Path-multiplicity alignments for tree-sibling networks

The alignment compares semi-binary tree-sibling time-consistent networks on the same labelled taxa. It matches roots and corresponding leaves, charges a positive integer gap $g$ for each unmatched vertex, and caps the Manhattan cost of each matched path-multiplicity vector pair at $2g$. The optimum is a metric on isomorphism classes. A zero score gives an isomorphism by reversible network reductions. [Original question, §7, p. 1488](https://doi.org/10.1093/bioinformatics/btn231)

The overlay marks shared and input-specific vertex and arc occurrences. Keeping either input’s marks recovers its graph and leaf labels. The figure aligns Cardona et al.’s non-tree-child example to a tree. [Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex)

The earlier tree-child method assigns the smaller graph into the larger by path-multiplicity vectors, and the BioPerl viewer highlights matched nodes and arcs. The symmetric gap cost uses the capped assignment formulation of GOSPA. [Tree-child assignment](https://doi.org/10.1109/TCBB.2007.70270) · [BioPerl viewer](https://doi.org/10.1186/1471-2105-9-175) · [GOSPA Proposition 1](https://doi.org/10.23919/ICIF.2017.8009645)

## Usage

The [Python implementation](implementation/align.py) accepts arcs and a mapping from leaf vertices to taxon labels. Use `align` for the optimum and partial bijection, `overlay` for the occurrence flags and `overlay_dot` for Graphviz source.

    python3 -B implementation/example.py
    python3 -B checks/verify.py
    python3 -B checks/verify_independent.py
    python3 -B checks/package.py --check

The checks compare against exhaustive assignments, enumerate independent paths and matchings, and test triangle inequalities, label recovery and zero-score isomorphisms.

## Lean scope

The registered proofs cover symmetry of the anchored optimum, the triangle inequality on common padded lists, omission of saturated pairs, preservation of path counts and zero-cost consequences, and recovery of vertex and arc occurrences and shared leaf positions from the overlay. The zero-optimum construction assumes Cardona et al.’s separation implication and existence of an anchored matching. The reduction proving source separation, equivalence of padding and anchored assignments, and polynomial implementation are manuscript or cited results. [Solution](lean/palomar/MuAlignment/Solution.lean) · [Comparator](lean/palomar/MuAlignment/comparator.json)

The [standalone source archive](palomar-source.tar.gz) pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Checksum](palomar-source.tar.gz.sha256)
