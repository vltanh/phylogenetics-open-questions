# Nonlocal profile realignment for Indelign

This draft addresses [kim2007.5](../../../questions/kim2007.5.json).
It optimizes a whole interleaving of fixed profiles and their
ancestral annotations at fixed model parameters. The move
preserves the alignment within each profile, explicit anchor
pins and optionally the exterior columns of a window. It
can open and move several gaps in a single proposal.

The scorer implements the branch widgets of Indelign Fig. 1C
with explicit event-boundary and length conventions. Geometric
length weights yield constant-size states on each branch. The
number of joint states grows exponentially with the number
of branches. A legacy ANNOTATE scorer can be used to accept
only improving proposals under its own event conventions.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` for the independent synthetic
checks. The
[standalone Palomar archive](submission/kim2007.5-profile-realignment-palomar.zip)
includes pinned Lean and Mathlib with twelve unfinished proof
targets. Lean and Comparator compilation are deferred.
