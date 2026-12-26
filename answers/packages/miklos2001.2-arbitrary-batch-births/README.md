# Arbitrary insertion batches in the Miklós–Toroczkai model

With singleton deletions, a scalar branching flow and an immigration
integral determine the marked generating functions for summable
insertion-batch rates. The manuscript gives coefficient error bounds
from finite rate input and characterizes conservativity and stationary
length. [Miklós and Toroczkai, §4](https://doi.org/10.1007/3-540-44696-6_1)

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Credits and claim correspondence](docs/CREDITS.md).
- [Lean proofs](lean/ArbitraryBirth/Main.lean) for the birth-series tail,
  finite-mean field bound, mark decomposition, root-of-unity filter, and
  Fourier sample and alias error bounds.
- [Exact time-jet checks](checks/verify.py) and
  [finite-time generator comparison](checks/check_finite_time.py).
- [Standalone source](submission/miklos2001.2-palomar.zip) and
  [checksum](submission/archive.sha256).

Run `python checks/verify.py` and `python checks/check_finite_time.py`
from this directory.
