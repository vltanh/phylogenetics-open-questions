# Minimum cuts for structured affine indel parsimony

Draft partial answer to [chindelevitch2006.4](../../../questions/chindelevitch2006.4.json).
It gives a linear-size minimum-cut representation for a class of the
directional opening charges in the original nonnegative affine model.
For a forced-present root, branching on a weighted tree vertex cover
extends the algorithm to all instances in that rooted subfamily.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Reference implementation](checks/solver.py) and [independent checks](checks/verify.py)
- [Lean model](lean/OpeningCuts/Model.lean) and [draft statements](lean/OpeningCuts/Results.lean)
- [Standalone Palomar source archive](submission/chindelevitch2006.4-affine-opening-cuts-palomar.zip) and [SHA-256](submission/SHA256SUMS)

Run the checks from this directory with Python 3.

    python3 checks/verify.py
    python3 checks/package.py --check

The solver takes edge costs and a binary leaf alignment. Direct cut
mode rejects an opening factor if neither stated representation applies.
The forced-root routine still solves it when the selected root lies in
every nonempty observed hull, by branching on the cover bits. Both
return the score and one optimal connected reconstruction when their
conditions hold. Exhaustive checks compare against the original weak
admissibility formulation.

Ten Lean proofs are unfinished. Lean compilation and Comparator are
deferred. The full generic affine problem and end-to-end ILP comparison
remain open.
