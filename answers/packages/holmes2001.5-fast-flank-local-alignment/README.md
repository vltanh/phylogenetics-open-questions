# Fast evolutionary flanks for local TKF91 alignment

The paper answers **holmes2001.5** with three TKF91 zones, where the slow central zone is surrounded by two faster zones and the boundaries are inferred. The likelihood and core-boundary marginals use one prefix lattice. The paper bounds the error of treating fast flanks as independent stationary words and shows the scale of acceleration needed as the flank lengths grow. In a specified regime, a shared core of polylogarithmic expected length remains detectable in the unsegmented words.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reproducible checks](checks/verify.py) for 3,125 rational PGF comparisons and 828 exact connector weights
- [Lean proofs](lean/FastFlank/Main.lean) and [credits and correspondence](docs/CREDITS.md)
- [Standalone Palomar source](submission/holmes2001.5-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` from this package directory and `lake build` from `lean/`. The Lean project proves all nine targets. Comparator checks the Solution against the original target signatures.
