# Certified pruning under overlapping long indels

This package gives a partial answer to fleissner2005.4. For a rooted
tree and a supplied leaf homology, it sums out internal states under
the two-flank Long Indel model. It allows subsequent deletions to cut
earlier insertions and adjacent ancestral positions. Gapless columns
separate the computation, and a probability bound controls the discarded
lengths and uniformization ticks.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md), [formal scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)
- [Draft Lean](lean/) and [pinned Palomar source](submission/palomar-source.tar.gz)

Run python3 checks/verify.py for the exact generator and full-identity
comparisons and the numerical likelihood enclosure. The reference
implementation accepts finite rational deletion profiles and times.
The manuscript also covers summable profiles with finite first moment.
Run python3 checks/package.py --check to check the archive.
