# Fast rank-sensitive balance scores and a growing-tree limit law

Question `fischer2023-balance.6`. Samyak and Palacios already constructed ranked-shape balance summaries. The manuscript gives fast evaluations for their F-matrix distances and a single-growing-tree Yule calibration. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and checks](docs/REPORT.md) · [Credits](docs/CREDITS.md).

The functions `score(parents)` and `distance2(left, right)` take the birth rank of the branch selected at each split after the root. The second returns the squared Euclidean distance between any two valid equal-size histories. Run `python checks/ranked.py` to reproduce the checks. The nine implementation proofs are unfinished. Lean compilation is deferred.
