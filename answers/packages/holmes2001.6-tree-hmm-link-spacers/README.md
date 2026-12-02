# TKF91 insertion processes between sites of a tree HMM

The draft answers **holmes2001.6** with a persistent match/delete scaffold, true TKF91 spacers and inherited column classes. A finite HMM evaluates the raw observation likelihood and class posteriors. The augmented branch process composes exactly. A stationary example shows how ignoring the hidden scaffold still breaks raw-word additivity.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py) and [credits and correspondence](docs/CREDITS.md)
- [Draft Lean statements](lean/TreeHMMSpacers/Main.lean)
- [Standalone Palomar source](submission/holmes2001.6-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` from this package directory. The seven Lean target proofs are unfinished. Lean and Comparator compilation were deferred.
