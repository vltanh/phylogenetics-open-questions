# Safe variable reduction for gapped-trace alignment

This draft answers **althaus2002.3** with exact forced-variable pair bounds, a shared-cut correction for arbitrary gap costs, and a certificate for restoring omitted variables and constraints. The method preserves the full optimization problem even when a starting candidate set is too small. Runtime on the larger BAliBASE reference sets remains unmeasured.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py) and [credits and Lean correspondence](docs/CREDITS.md)
- [Draft Lean targets](lean/SafeTrace/Main.lean)
- [Standalone Palomar source archive](submission/althaus2002.3-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` from this package directory. Seven Lean proofs remain unfinished. Lean and Comparator compilation were deferred.
