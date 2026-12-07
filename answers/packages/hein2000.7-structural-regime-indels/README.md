# A reversible structural category chain with insertions and deletions

A reversible process on words of variable length gives each category its own edit rates. The equilibrium category sequence has a prescribed positive Markov law conditional on length. A killed finite-state calculation bounds the raw leaf likelihood using the root length tail and the stationary crossing flux.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact arithmetic checks](checks/verify.py) and [independent rate and pruning checks](checks/review.py)
- [Lean proofs](lean/StructuralRegimes/Main.lean) and [proof correspondence](docs/CREDITS.md)
- [Standalone Lean source](submission/hein2000.7-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` and `python checks/review.py` from the package directory. The registered Lean proofs cover the normalized word law, local edit balance, geometric and regional birth rates, reverse deletion flux and convergence of the cutoff bound. The full process and the tree likelihood guarantee are manuscript proofs.
