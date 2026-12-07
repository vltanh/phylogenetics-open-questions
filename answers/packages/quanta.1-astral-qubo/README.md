# An exact production QUBO for maximum quartet support

This package addresses the ASTRAL target in QUANTA's question `quanta.1`. The QUBO computes the exact weighted quartet support optimum for a supplied family of allowed splits. Using all splits gives the unrestricted problem. The encoding has one bit per productive, reachable cluster rule, an incumbent-gap penalty and an exact nearest-tree repair.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Research context](RESEARCH_NOTE.md)
- [Exact coefficient and decoder reference](code/astral_qubo.py) and [verification record](VERIFICATION.md)
- [Lean model](lean/AstralQubo/Model.lean), [Palomar metadata](lean/palomar/AstralQubo/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` with Python 3.10 or later. The standard-library reference uses exact rational arithmetic. The Lean package proves the cardinality slack, conserved energy, incumbent-gap penalty and Hamming identity. The combinatorial tree correspondence, fractional mixtures and repair recurrence are manuscript results.
