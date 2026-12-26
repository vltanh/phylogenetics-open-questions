# Parsimony intervals for SPR search from incompatible split trails

This draft addresses [beiko2006.3](../../../questions/beiko2006.3.json).
The score of one binary character over all binary refinements of an
unresolved target fills the integer interval between its minimum vertex
cut and minimum edge cut. The interval gives a consistent A* lower
bound using characters induced by the initial incompatible reference
splits. A caterpillar family separates this bound from the original
trail endpoint count by a linear factor.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Prior work and scope](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

The algorithm considers unrooted binary SPR paths to a possibly
multifurcating target. Unresolved intermediate states, integration with
EEEP's trajectory constraints and comparative performance on its native
inputs remain open. The finite check uses synthetic topologies.

Run `python3 checks/verify.py` from this directory. The Lean draft
contains six explicitly unfinished targets. The [Palomar source
archive](submission/beiko2006.3-trail-parsimony-intervals-palomar.zip)
includes the paper, pinned Lean environment, challenge and solution,
Comparator metadata and finite check. Lean and Comparator compilation
are deferred.
