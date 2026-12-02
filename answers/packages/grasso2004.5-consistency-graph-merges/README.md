# Library consistency in Progressive POA

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The construction uses the initial weighted residue-pair library and its T-Coffee extension to score matches between two partial-order alignment graphs. A library contribution is charged once, at the guide node where its endpoint sequences meet. Position-specific gaps and sequence weights are supported. The exact graph merge separates the two predecessor scans and returns paths whose matched-column quotient preserves all marked input threads.

The progressive score is optimal at each fixed merge. Global multiple-alignment optimality and biological benchmark improvements remain outside the result.

Run `python checks/verify.py` to reproduce 17,718 routed residue-pair checks, 17,989 graph-DP cell comparisons, and 480 acyclic fusion checks. Five Lean statements have unfinished proofs. Lean compilation and Comparator were deferred. [Credits and proof scope](docs/CREDITS.md)
