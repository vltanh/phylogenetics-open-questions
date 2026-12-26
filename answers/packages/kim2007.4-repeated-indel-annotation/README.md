# Certified repeated-indel annotation on a fixed leaf alignment

This draft addresses [kim2007.4](../../../questions/kim2007.4.json).
It computes continuous-time indel likelihoods for a fixed tree
and leaf alignment, including overlapping or repeated events.
Temporary residues can contribute events even when they leave
no leaf column. The full state mode scores specified internal
gap masks. The reduced mode forgets an inherited tag where it
has no observed descendant.

The error bound covers both length overflow and truncation of
the virtual clocks. The implementation uses exact rational
series coefficients and rational exponential bounds. Its state
space grows with the length cap and the number of labels.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` for the independent finite checks.
The [standalone Palomar archive](submission/kim2007.4-repeated-indel-annotation-palomar.zip)
includes pinned Lean and Mathlib with twelve unfinished proof
targets. Lean and Comparator compilation are deferred.
