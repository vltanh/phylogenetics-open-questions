# Best circular-interval ultrametric fits in quadratic time

**Claimed · makarenkov1997.6.** Given a circular order, find the ultrametric hierarchy of least worst-case error among all hierarchies whose clusters are arcs of that circle. The algorithm optimizes every position at which to open the circle in **O(n²) time and space**, including the original quadratic Yushmanov ordering when used. The same bound applies to finding all openings that meet pair-specific upper and lower distance limits. [Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question, p. 206](https://doi.org/10.1090/dimacs/037/11)

On four objects a metric gives single linkage a cluster that is disconnected in its Yushmanov order. The circular fit on that example has optimum error 2, compared with 5/2 for a suboptimal opening. The chosen circular order is an input. Searching every possible starting pair or ordering on noisy data is a larger optimization problem.

## Usage

From this directory run the independent checks with Python 3.

```sh
python -B checks/test_fit.py
```

```python
from checks.fit import fit, fit_bands, yushmanov

D = [[0,6,5,10], [6,0,6,9], [5,6,0,6], [10,9,6,0]]
order = yushmanov(D, first=0, last=3)
error, seam_label, ultrametric, seam_errors = fit(D, order)
assert error == 2 and seam_label == 2
```

The input may contain off-diagonal zeros and repeated dissimilarities. The seam lies immediately after the returned label in the supplied order. `seam_errors` follows that order. `fit_bands(lower, upper, circle)` returns all feasible seam labels and one fitted matrix. Rational input supports exact numerical results. [Algorithm](checks/fit.py) · [Independent checks](checks/test_fit.py)

Validation compared 845 seams across 130 circles with direct fits, 260 band instances, 64 exhaustively enumerated four-taxon fits, 75,205 adjacent rectangles and 2,000 one-dimensional ranges. The original Yushmanov front end, classical subdominant centering, earlier contiguity-constrained clustering and multidimensional range maxima are distinguished in the literature section.

## Lean and Palomar

**Uncompiled Lean draft.** Six public statements and proof bodies cover the subdominant inequality, gap caps, radius feasibility, the attained minimax radius, minimization across openings and a rectangle maximum identity. The manuscript supplies the hierarchy and range-query constructions and complexity analysis. The metadata contract, v0.4 schema, shared definitions and static source rules passed. Compilation, Comparator and kernel audit remain pending. [Library](lean/CircularUltra/Results.lean) · [Challenge](lean/palomar/CircularUltra/Challenge.lean) · [Solution](lean/palomar/CircularUltra/Solution.lean) · [Metadata](lean/palomar/CircularUltra/formalization.yaml) · [Credits](docs/CREDITS.md)

Standalone branch `palomar/makarenkov1997.6-circular-ultrametric` has Lean root `lean/`.
