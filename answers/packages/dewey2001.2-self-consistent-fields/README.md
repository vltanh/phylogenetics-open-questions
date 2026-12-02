# Self-consistent alignment fields for sequences of unequal length

This draft answers **dewey2001.2** with two profile iterations for variable-length sequences. Each update uses an arbitrary-gap pair partition calculation. The average-log update raises a variational bound, and the arithmetic update uses Dewey’s proposed weight average. Both have explicit weak-interaction convergence conditions. The paper bounds the full projected-pair partition for its stated column convention.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py) and [credits and Lean correspondence](docs/CREDITS.md)
- [Draft Lean targets](lean/AlignmentFields/Main.lean)
- [Standalone Palomar source archive](submission/dewey2001.2-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` from this package directory. Seven Lean proofs remain unfinished. Lean and Comparator compilation were deferred.
