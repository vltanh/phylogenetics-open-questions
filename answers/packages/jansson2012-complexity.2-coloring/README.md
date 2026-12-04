# Chromatic certificates for minimally resolved rooted supertrees

This package partially answers **jansson2012-complexity.2**. Two graphs on the
non-singleton root Aho blocks give lower and upper chromatic certificates.
For a flat instance with matching certificates, ordinary coloring gives an
exact solution in time polynomial in the input size times two to the number
of non-singleton blocks. In general, a proper coloring of the close-pair
graph needs a simultaneous laminar completion. The package gives a
polynomial-time check for each proposed coloring.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work](SOURCE_AUDIT.md)
- [Exact reference solver](checks/solve.py) and [synthetic checks](checks/verify.py)
- [Draft Lean targets](lean/MinRSColoring/Main.lean) and
  [standalone Palomar archive](submission/palomar-submission.tar.gz)

Run with Python 3.10 or later and no external Python packages.

    python checks/solve.py checks/example.json
    python checks/verify.py

The input gives a positive leaf count and triplets as zero-based integer triples.
The first two positions identify the close pair. The third is the outgroup.
The output is the minimum internal-vertex count and a tree encoded as nested
lists. Inconsistent triplets produce an empty optimum and tree. The
general coloring search can be very expensive. Its theoretical bound is in
the number of distinct close pairs, while the direct reduction has at most
half as many graph vertices as taxa.

The seven-leaf fixture shows that individually feasible merges can be invalid
when imposed together. One exact optimum has four internal vertices. The
flat examples use connected evidence distributed across different witnesses.
The unrestricted direct ordinary graph reduction and the original running time
remain open here.

The Lean draft has nine explicit proof placeholders and pinned dependencies.
Lean and Comparator runs were deferred. Jesper Jansson, Richard S. Lemence
and Andrzej Lingas posed the question. The Project Lead directed the work.
OpenAI Codex assisted with source review, proof development, code, checks,
and draft Lean. See [LICENSE](LICENSE).
