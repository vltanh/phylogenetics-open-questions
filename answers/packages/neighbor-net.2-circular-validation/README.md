# Validating a Neighbor-Net order and its conflicting splits

A simultaneous error bound for the pairwise distances gives simultaneous intervals for the signed circular split coordinates in any reported order. The order may be selected from the same data. A significantly negative coordinate rejects the reported circular cone. A separate test uses a quartet selected from the strongest pair of crossing chords. Its four-point gap can rule out every additive tree, even if the reported order is wrong. The crossing and quartet calculation takes $O(n^2\log n)$ time after the order and distances are available.

The test controls false positives for every additive population distance and is consistent against fixed nonadditive circular distances when the order comes from the classical Neighbor-Net procedure. It is a partial answer to the question about statistical interpretation and validation because it addresses a specified pair-distance experiment and selected-order validation. Biological mechanisms behind departures from additivity need additional modeling. [Bryant and Moulton (2004), Discussion p. 263](https://doi.org/10.1093/molbev/msh018)

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Validation algorithm](code/validate_order.py) and [exact executable checks](code/check.py)
- [Draft Lean definitions](lean/CircularValidation/Core.lean) and [theorem statements](lean/CircularValidation/Results.lean)
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)
- [Formalization and check report](docs/REPORT.md) and [credits](docs/CREDITS.md)

Pass a symmetric zero-diagonal distance matrix indexed in the reported circular order and a simultaneous error radius to `validate(distance, epsilon)`. Results include signed weights, the common interval half-width, any split coordinates violating the cone, the proposed quartet, and its rejection decision. The checks can be run with `python -B code/check.py` from this package. The reference implementation accepts rational distances for exact checks.

All eleven Lean proofs are unfinished. Lean and Palomar Comparator compilation were deferred.
