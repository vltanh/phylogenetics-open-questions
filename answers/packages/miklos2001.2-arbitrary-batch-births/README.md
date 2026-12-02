# Arbitrary insertion batches in the Miklós–Toroczkai model

This draft answers **miklos2001.2** for the original singleton-deletion model. One scalar flow supplies all three founder-status generating functions for arbitrary summable insertion rates. The paper gives a computable coefficient certificate, identifies when the minimal process is nonexplosive, and characterizes its stationary length law.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py) and [credits and Lean correspondence](docs/CREDITS.md)
- [Draft Lean targets](lean/ArbitraryBirth/Main.lean)
- [Standalone Palomar source archive](submission/miklos2001.2-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` from this package directory. Seven Lean proofs remain unfinished. Lean and Comparator compilation were deferred.
