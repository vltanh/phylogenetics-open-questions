# An implicit diagram for high-dimensional local alignment

A draft represents the optimal local paths for arbitrary strings and a freely varying symmetric substitution matrix, including ties and affine gap charges. The description is linear in the size of the alignment graph. Fixing the optimal edge set gives a linear inverse problem. For protein strings of length 381 an explicit listing can require at least $2^{190}$ distinct summaries on full-dimensional regions and $3^{190}$ distinct sets of optimal paths including ties.

[Question](../../../questions/waterman1992.4.json) · [Waterman, Eggert and Lander](https://doi.org/10.1073/pnas.89.13.6090) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## A cell includes its ties

An edge label records exactly which edges occur on some optimal path. Retaining those edges gives all optimal paths at that point. To find parameters producing that label, require zero slack on those edges and positive slack elsewhere. Internal vertices with an included incoming edge must have an included outgoing edge and vice versa. Every included edge then belongs to a complete path. Shared parameters can constrain several such diagrams simultaneously.

## Example

Use Python 3.10 or later with `z3-solver`. From `checks/` the following finds a cell for local alignment under a symmetric matrix. Each gap run costs the opening charge plus the extension charge times its length. Both charges can be free and nonnegative. The default opening and extension charges are zero and one.

```python
from regions import Diagram, Grid

grid = Grid("AC", "CA")
diagram = Diagram(grid, opening=None, extension=None)
diagram.solver.add(diagram.score["A", "C"] > 0)
label, scores, opening, extension = next(diagram.cells())
best, edges = grid.locate(scores, opening, extension)
assert label == edges
```

Use `diagram.solver.add(diagram.label(label))` to restrict the parameters to exactly that label. Add rational linear constraints with the Z3 API. For independent point location supply integer or `Fraction` values with sorted letter-pair keys. Each start and end position is part of the path. Zero-cost terminal gap moves can create extra ties.

The [implementation](checks/regions.py) enumerates by excluding previously returned labels. Calling `cells(prefix_search=True)` instead visits feasible bit prefixes in depth-first order. Each output includes a rational witness checked by forward and backward passes. The feasibility calls can be expensive, and the explicit output can grow exponentially.

## Reproduction

Run `python3 -B checks/test_regions.py` to compare both enumerators with exhaustive path constraints on short strings and to test an inverse query with a synthetic protein alphabet. The [test](checks/test_regions.py) checks the marker family at and away from the threshold. Run `python3 -B checks/verify.py` for the [unit-gap examples](checks/results.json), including score checks at length 381.

From `lean/` run `lake build` followed by `lake env lean scripts/Audit.lean`. The audit checks the solution separately from the statement templates. The [comparator](lean/palomar/LocalAlignmentRegions/comparator.json) lists the public theorems. The [standalone archive](palomar-source.zip) includes these sources, the manuscript and the independent checks. Run `python3 checks/package.py --check` from the package root to check the archive and its [checksum](palomar-source.zip.sha256).

## Proof map

Lean proves the local marker construction for the fixed unit gap penalty, including strict-cell openness, uniqueness under nonpositive ordinary scores away from threshold and the bounds for summaries and path sets. For finite acyclic path families it proves the equivalence between optimal edge sets and the incident edge and potential constraints, up to translation of potentials. It proves weak feasibility for retaining the specified paths. The manuscript gives the grid encoding, interpolation for relative closure, size and enumeration analysis. The implementation and its solver run outside Lean.

The [definitions](lean/LocalAlignmentRegions/Defs.lean) use lists of alignment steps for the marker proof and abstract edge lists for the graph theorem. The public names below belong to `LocalAlignmentRegionsChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `compact_formula` | [Best](lean/LocalAlignmentRegions/Best.lean) | Theorem 1, marker coverage and formula |
| `every_subset_has_cell` | [Cells](lean/LocalAlignmentRegions/Cells.lean) | Theorem 1, strictly negative cells and openness |
| `openCell` | [Cells](lean/LocalAlignmentRegions/Cells.lean) | Theorem 1, strictly negative cells and openness |
| `input_lengths` | [Pairs](lean/LocalAlignmentRegions/Pairs.lean) | Section 2, input lengths |
| `many_cells` | [Distinct](lean/LocalAlignmentRegions/Distinct.lean) | Theorem 1, full-dimensional regions |
| `telescope` | [Tight](lean/LocalAlignmentRegions/Tight.lean) | Section 3, potential conditions |
| `certified` | [Tight](lean/LocalAlignmentRegions/Tight.lean) | Section 3, potential conditions |
| `potentials` | [Tight](lean/LocalAlignmentRegions/Tight.lean) | Section 3, potential conditions |
| `penalize` | [Tight](lean/LocalAlignmentRegions/Tight.lean) | Theorem 2, perturbing inactive edges |
| `recover` | [Diagram](lean/LocalAlignmentRegions/Diagram.lean) | Theorem 2, optimal path sets |
| `exactCell` | [Diagram](lean/LocalAlignmentRegions/Diagram.lean) | Theorem 2, optimal path sets |
| `closedCell` | [Diagram](lean/LocalAlignmentRegions/Diagram.lean) | Section 3, retention under weak inequalities |
| `trimEdges` | [Live](lean/LocalAlignmentRegions/Live.lean) | Theorem 2, incidence at internal vertices |
| `diagram` | [Main](lean/LocalAlignmentRegions/Main.lean) | Theorem 2, exact active edges |
| `strictSummary` | [Ties](lean/LocalAlignmentRegions/Ties.lean) | Theorem 1, uniqueness away from the threshold |
| `tieCells` | [Ties](lean/LocalAlignmentRegions/Ties.lean) | Theorem 1, paths including threshold ties |
