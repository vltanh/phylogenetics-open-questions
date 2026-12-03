# The source pair can change the final beam-through alignment

A four-row counterexample answers [cao2005.1](../../../questions/cao2005.1.json) for the exact matching case of the original beam-preserving procedure. Starting with pair (1, 2) forces the full-height beam KQ. Starting with (1, 3) forces LW. This holds whether the first stage uses one pair or continues through all input rows using the indicated disjoint pairs. Two rows disagree on the order of KQ and LW, so no final alignment can preserve both.

All four unpadded pairwise optima are unique with the score in Example 1. The witness also works with arbitrary row-private flanking padding and an open region of linear scores. The conclusion concerns the original recursive cuts. The later proposals for independent reruns and optimization are documented separately. [Cao, Shen and Gong, §§2–3 and 5](https://doi.org/10.1109/ICMLC.2005.1527954), [Cao, Xiao and Peng, §§2–4](https://www.scientific.net/KEM.439-440.35).

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact replay](checks/verify.py)
- [Draft Lean definitions](lean/BeamDependence/Defs.lean) and [results](lean/BeamDependence/Results.lean)
- [Standalone Palomar source](submission/palomar-source.tar.gz)
- [Formalization scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)

Run the replay with Python 3 and its standard library.

    python checks/verify.py

The replay checks optimal paths, exact beam candidates and anchored completions. It tests 20 combinations of score scheme and padding. The four Lean proofs remain unfinished. Lean elaboration and Palomar Comparator were deferred.
