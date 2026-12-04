# Tree fitting with a fixed short-distance cutoff

Draft answer to [kim1999-threshold-fitting.1](../../../questions/kim1999-threshold-fitting.1.json)
from §8 of the 1999 tutorial by Junhyong Kim and Tandy Warnow. With
each positive fixed cutoff, the thresholded nearest-tree problem is
NP-complete and inherits the ordinary (9/8) approximation hardness.
Padding also makes the density of short pairs arbitrarily small.

The draft gives a decomposition by the connected components of the
short-pair graph, an exact algorithm parameterized by maximum component
size, and a quadratic forest case. The positive-length version can
have an infimum without an optimizer. The forest result decides exact
positive feasibility and constructs a witness.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checker](checks/verify.py), run with `python checks/verify.py`
- [Draft Lean](lean/) and [standalone Palomar archive](threshold-fit-palomar.zip)

The checker verifies 1,014 forest instances with rational arithmetic plus
an unattained-infimum example. OpenAI Codex developed the package under
vltanh's direction. The general approximation question remains open in the
draft. Lean and Comparator compilation were deferred.
