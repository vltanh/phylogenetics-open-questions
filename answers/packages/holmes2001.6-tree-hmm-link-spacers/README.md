# TKF91 insertion processes between sites of a tree HMM

The model for `holmes2001.6` combines a persistent match/delete scaffold and inherited column classes with independent TKF91 spacers. A finite multi-output HMM evaluates leaf likelihoods and class posteriors. The augmented process composes along an edge. Hidden scaffold letters can cause the stationary conditional raw-word kernels to fail that composition.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact finite comparisons](checks/verify.py) and [emitting-automaton oracle](checks/oracle.py)
- [Credits and Lean correspondence](docs/CREDITS.md)
- [Standalone source archive](submission/holmes2001.6-palomar.zip) and [checksum](submission/archive.sha256)

Run `python3 checks/verify.py` and `python3 checks/oracle.py` from this package. In `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](lean/palomar/TreeHMMSpacers/comparator.json) targets the spacer boundary laws, independent site pruning, finite silent solve and compression.
