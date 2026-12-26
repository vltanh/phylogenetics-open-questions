# Global likelihood search for Brownian population trees

A draft gives an exact algebraic search over population tree forms for the rooted clock likelihood with a fitted mean and for Brownian contrasts with clock or free variances. It bounds competitive lengths for distinct observations, detects unbounded likelihood for duplicates and handles continua of optimal lengths. The character metric is fixed up to scale.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Rooted question](../../../questions/cavallisforza1967.6.json) · [Contrast question](../../../questions/felsenstein1973.1.json) · [Published methods](../cavallisforza1967.6-brownian-topology-search/README.md)

## Exact search

The original branch-density product is unbounded on rooted binary forms with at least three contemporary tips. The [search](fit.py) handles the observational likelihoods. The mode `root` fits the root mean under a clock. The modes `clock-contrast` and `free-contrast` use differences to the first observation under clock and free variances respectively. Input rows give independent Brownian characters or coordinates whitened by a fixed metric. Use integers or quoted rationals for exact input.

Use Python with `sympy==1.14.0` and `z3-solver==5.5.0.0`. From this directory run

```sh
echo '[[0,0],[1,0],[0,2],[1,2]]' | python3 -B fit.py root
echo '[[0],[1],[3],[5]]' | python3 -B fit.py clock-contrast
python3 -B check.py
```

Output gives the optimal fitted determinant and a witness per minimizing face. A face lists clades with zero-based labels. For clock models the values are internal ages, including the root age at the full clade. For free contrasts a clade specifies the positive edge opposite leaf 0 and its value is the variance. Missing edges in a binary refinement have zero variance. A face can contain a continuum of solutions. Polynomial conditions in Section 4 describe the full minimizing set. Repeated rows give `unbounded`. Solver failure raises an exception.

The algorithm enumerates tree forms and uses exact polynomial tests. Its cost grows quickly, and even small systems can be slow. [Tests](check.py) include an independent pruning computation, algebraic values, relabellings, star boundaries, repeated rows and the rectangle continuum.

## Proof map

Lean proves the singularity inequality, local energy identities, recursive separation and length bounds, scale fit, stationary conditions and global comparison from compact coverage and critical-point inclusion. It verifies the three-tip threshold and rectangle inequalities. The manuscript derives the Gaussian and tree interpretations, covers the faces and proves finiteness by semialgebraic projection and Sard’s theorem. Software and tests are separate.

[Definitions](lean/BrownianSearch/Defs.lean) encode a join by the nearest-leaf distance, effective variance, pivots and lengths. [Bounds](lean/BrownianSearch/Bounds.lean) and [Energy](lean/BrownianSearch/Energy.lean) derive separation and compactness estimates. [Profile](lean/BrownianSearch/Profile.lean) and [Global](lean/BrownianSearch/Global.lean) give comparison and stationarity tests. [Threshold](lean/BrownianSearch/Threshold.lean) treats Thompson’s root-age ratio. [Rectangle](lean/BrownianSearch/Rectangle.lean) treats split equality and exclusion.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/BrownianSearch/Solution.lean). The [Challenge](lean/palomar/BrownianSearch/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `BrownianSearchChallenge` | Manuscript or source |
|---|---|
| `harmonic` | Section 3, pivot bounds |
| `prune` | Section 3, pivot bounds |
| `factor` | Section 3, pivot bounds |
| `edgeBound` | Section 3, pivot bounds |
| `completePair` | Section 3, residual energy and compactness |
| `mergeEnergy` | Section 3, residual energy and compactness |
| `pathEnergy` | Section 3, residual energy and compactness |
| `separation` | Section 3, residual energy and compactness |
| `box` | Section 3, residual energy and compactness |
| `attained` | Section 3, residual energy and compactness |
| `scaleFit` | Sections 2 and 4, scale and face tests |
| `compareScores` | Sections 2 and 4, scale and face tests |
| `face` | Sections 2 and 4, scale and face tests |
| `reduced` | Sections 2 and 4, scale and face tests |
| `bestFace` | Sections 2 and 4, scale and face tests |
| `collapse` | Section 1, shrinking edge |
| `shapeIdentity` | Section 5, Thompson threshold |
| `increasing` | Section 5, Thompson threshold |
| `shapeD` | Section 5, Thompson threshold |
| `minimumAt` | Section 5, Thompson threshold |
| `threshold` | Section 5, Thompson threshold |
| `productBound` | Section 6, continuum of optima |
| `splitBound` | Section 6, continuum of optima |
| `horizontal` | Section 6, continuum of optima |
| `vertical` | Section 6, continuum of optima |
| `diagonal` | Section 6, continuum of optima |
| `stationaryShape` | Section 4, optimization |
| `globalFit` | Section 4, optimization |
| `family` | Section 6, horizontal minima |
| `onlyCherry` | Section 5, competing strict cherry |
