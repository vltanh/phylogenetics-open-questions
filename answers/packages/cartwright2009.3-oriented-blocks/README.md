# Oriented ancestral blocks for unaligned sequence pairs

This package gives a partial answer to `cartwright2009.3`. It separates
insertions and deletions in a block-emitting pair model and identifies their
rates, length laws and the position of the two-leaf ancestor in a restricted
class. The main inverse allows zeta block lengths and assumes a known
ancestral block-count law, unequal branches and shared event clocks.
A second regime covers equal branches with disjoint length supports.
The stationary reversible calculation explains when orientation is lost.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md), [formal scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)
- [Draft Lean](lean/) and [pinned standalone Palomar source](submission/palomar-source.tar.gz)

From this directory, run `PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py`
and `python3 checks/package.py --check`. The likelihood calculator uses exact
rational examples. For a given sequence pair it needs only the length masses
through the larger observed sequence length, even for distributions of
unbounded support.
