# Cubic nonadaptive testing of full quartet consistency

This draft answers `lin2026-strong.2` with a polynomial-time nonadaptive one-sided tester using \(O(\varepsilon^{-3}\log(1/\delta))\) quartet queries. The tester accepts every tree-derived complete input and rejects an \(\varepsilon\)-far input with probability at least \(1-\delta\).

- [Paper](docs/paper.pdf), [TeX source](docs/paper.tex) and [mathematical and formal scope](docs/RESEARCH.md)
- [Tester implementation](src/anchor_quartets.py) and [exact synthetic checks](checks/verify.py)
- [Lean helper proofs](lean/README.md), [standalone Lean source](AnchorQuartets-source.tar.gz) and [complete archive](submission.zip)
- [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` from this directory to check anchored decoding, collision geometry, and conditional pair symmetry.
