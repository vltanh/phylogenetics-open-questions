# Best circular-interval ultrametric fits in quadratic time

**Literature answer with Claimed extensions · makarenkov1997.6.** Given a circular order, find the ultrametric hierarchy of least worst-case error among all hierarchies whose clusters are arcs of that circle. The algorithm optimizes every position at which to open the circle in **O(n²) time and space**, including the original quadratic Yushmanov ordering when used. The same bound applies to finding all openings that meet pair-specific upper and lower distance limits. [Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question, p. 206](https://doi.org/10.1090/dimacs/037/11)

On four objects a metric gives single linkage a cluster that is disconnected in its Yushmanov order. The circular fit on that example has optimum error 2, compared with 5/2 for a suboptimal opening. The chosen circular order is an input. Searching every possible starting pair or ordering on noisy data is a larger optimization problem.

Murtagh (1985, Section 5.2, p. 124) already gives quadratic contiguity-constrained complete linkage. Applying it to the cycle or path supplied by a Yushmanov order is an immediate specialization that answers the original broad request for a quadratic hierarchy different from single linkage. This composition is our explicit deduction from published methods. The all-openings uniform optimum and interval-band algorithm here remain Claimed. [Published method, p. 124](https://raw.githubusercontent.com/mda-sw/library/master/Murtagh1985/Chap_5.pdf)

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

**Lean verified.** All six original targets pass the pinned build, target audits, NanoDa and Lean. The enforcing whole-library audit checks 37 declarations with only standard axioms. Three proof steps were repaired without changing any statement, definition, Challenge/Solution or configuration. Formal coverage is the explicit abstract incidence/extremum system, cap and radius identities, minimizing over openings and rectangle maximum arithmetic. The concrete interval/hierarchy bridge, extrema construction, data structures and complexity are manuscript proofs. [Library](lean/CircularUltra/Results.lean) · [Challenge](lean/palomar/CircularUltra/Challenge.lean) · [Solution](lean/palomar/CircularUltra/Solution.lean) · [Metadata](lean/palomar/CircularUltra/formalization.yaml) · [Credits](docs/CREDITS.md)

Standalone branch `palomar/makarenkov1997.6-circular-ultrametric` has Lean root `lean/`.

[Source review and formal coverage](docs/VERIFICATION.md) · [Review packet](SUBMISSION.md) · [Checked standalone archive](submission.zip).
