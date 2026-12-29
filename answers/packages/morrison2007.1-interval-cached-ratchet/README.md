# Certified likelihood reuse in a phylogenetic ratchet

Partial answer to `morrison2007.1`. The draft preserves deterministic capped
search phases using exact memoization and certified bounds after a change in
site weights. It tests the method on synthetic binary-state trees with four
and five taxa. Native PAUP* behavior and wall-clock competitiveness with GARLI
remain open.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Draft Lean](lean/CachedRatchet/Results.lean) and [Palomar snapshot](SUBMISSION.md)

Run `python3 checks/verify.py` for the exact verification.
