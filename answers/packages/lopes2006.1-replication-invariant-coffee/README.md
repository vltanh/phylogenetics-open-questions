# A replication-invariant consistency score for graph-encoded alignments

This draft addresses [lopes2006.1](../../../questions/lopes2006.1.json).
It adapts normalized COFFEE to a variable-length bitmask path and
divides each class-pair weight among exact duplicate rows. The
optimum is unchanged by replicating classes. One representative
per class can be selected deterministically without lowering
the score. Ordinary percent-identity COFFEE can reverse a
ranking after rows are copied.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Prior work](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` for the independent finite checks.
Published experiments implemented COFFEE in Gondro and Kinghorn's
MSA-GA. The draft evaluates the score on the Lopes–Moritz
representation, with native-program timing and biological
benchmark comparisons outside the result.

The [standalone Palomar archive](submission/lopes2006.1-replication-invariant-coffee-palomar.zip)
includes pinned Lean and Mathlib, twelve unfinished proof targets,
the manuscript and executable checks. Lean and Comparator
compilation are deferred.
