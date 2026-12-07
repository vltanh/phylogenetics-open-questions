# Adaptive skeletons for finite posterior surveys

[Catalogue question bhatnagar2011.4](../../../questions/bhatnagar2011.4.json) asks for an efficient way to choose a survey skeleton from the current posterior law. Local simplexes formed from coordinate minima give explicit barycentric rounding. A dynamic program optimizes the charged pruning of a finite hierarchy, and occupied-cell bounds quantify the quadratic gap. For binary laws, Monge chord costs give a faster knot algorithm that is globally exact for quadratic and convex piecewise-linear losses. The higher-dimensional result covers charged hierarchies.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [primary sources](docs/SOURCES.md)
- [Exact implementation](checks/adaptive.py). Run `python checks/verify.py` and `python checks/independent.py` for exact synthetic checks of the binary optima, grid separation, adaptive pruning and recursive bounds.
- [Lean coverage](docs/FORMALIZATION.md), [Palomar metadata](lean/palomar/AdaptiveSurvey/formalization.yaml) and [Comparator configuration](lean/palomar/AdaptiveSurvey/comparator.json)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)
