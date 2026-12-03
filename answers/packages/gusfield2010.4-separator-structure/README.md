# When partition-intersection graphs have few minimal separators

Partial answer to [gusfield2010.4](../../../questions/gusfield2010.4.json). A supplied chordal completion bounds all minimal separators and separately bounds the number of illegal separators and the size of Gusfield's MSP integer program. The bounds apply to the paper's grouped binary construction through nested cuts, outgroup-state defects and lost co-occurrences under independent masking.

A compatible binary partial-data family has exponentially many distinct illegal-separator coverage inequalities but only linearly many variables. One legal separator covers all the illegal separators in that family.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](docs/SOURCES.md) · [Lean scope](docs/FORMAL_SCOPE.md) · [Palomar archive](submission/palomar-source.tar.gz)

Run `python checks/verify.py` for exact tests and `python checks/package.py --check` to check the source archive. Eight Lean proofs remain unfinished. Compilation was deferred.
