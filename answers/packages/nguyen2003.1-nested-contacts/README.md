# Affine structural alignment with nested reference contacts

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The score adds soft contact consistency to weighted sum-of-pairs alignment. One contact may score using both matched target endpoints. If reference contacts form a crossing-free matching, the target can have arbitrary topology. The exact pair-stage algorithm runs in $O((m+1)(n+1)^3)$ time and uses $O((m+1)(n+1)^2)$ table entries. For a reference-centred collection of pair scores, all optimal alignments to the reference can be realized in one multiple alignment.

The result supplies a structural objective on PHGA candidates and an exact tractable regime. The original 2003 conclusion was checked against the catalogue excerpt and the official abstract. The previous 2002 paper supplied details of the PHGA scoring, representation and search. The draft puts no assumption on the quality of structural hints and evaluates no real protein families.

Run `python checks/verify.py` to reproduce 684 comparisons with complete alignment enumeration and 300 exact star projections. Three Lean statements have unfinished proofs. Lean compilation and Comparator were deferred. [Credits and proof scope](docs/CREDITS.md)
