# Reversible word likelihoods with block edits

A continuous-time model on a finite alphabet combines overlapping block indels, inversions, and position- and context-dependent substitutions. The geometric product law is reversible, and killed length projections give certified additive likelihood intervals.

- [Generator, nonexplosion, and likelihood bounds](docs/paper.md)
- [Exact rational checks on synthetic words](checks/verify.py)
- [Lean statements and scope](lean/palomar/ReversibleWords/formalization.yaml)

Run `python checks/verify.py` from this directory. Run `lake build` from `lean/`. The archive contains the manuscript, executable checks and Palomar interfaces.
