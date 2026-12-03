# Integral flows and exact block interfaces for the indel likelihood problem

Draft answer to [`chindelevitch2006.5`](../../../questions/chindelevitch2006.5.json).
For the fixed-alignment tree HMM of Diallo, Makarenkov and Blanchette, a
signature-based transition graph retains each positive history and its exact
weight. A flow ILP on the graph has an integral relaxation. Rank-one cuts
certify independent likelihood-block optimization and posterior factorization.

The exact prototype checks all 81 partial or complete binary quartet
observations, 2,116,311 bridge transitions over 64 small synthetic instances,
and both the maximum and total whole-path weights. A guarded two-column
fixture has 688,899 original state-pair candidates and 1,670 positive arcs
in the compact trellis. Complexity in number of leaves can remain exponential.
The alignment, tree and parameters are fixed.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Pinned draft Lean and standalone Palomar archive](SUBMISSION.md)

Run `python3 checks/verify.py` for the rational prototype replay. Eight proofs
are unfinished. Lean and Comparator compilation were deferred.
