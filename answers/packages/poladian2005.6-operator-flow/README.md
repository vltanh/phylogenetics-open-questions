# Distance-matrix diversity under Poladian's crossover

This package gives a partial answer to `poladian2005.6`. At the source's blend
parameter, neutral row crossover multiplies entry variances by `4/3`. It also
attenuates covariances by factors determined by the overlap of the two taxon
pairs. The draft derives finite-population dispersion bounds and an exact
calculation of one-step neighbor-joining transition probabilities. Repair-free
quartets exhibit both an increase and a decrease in topology diversity.

- [Manuscript (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md), [formal scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)
- [Draft Lean](lean/) and [standalone Palomar source](submission/palomar-source.tar.gz)

From this directory, run `PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py` for
the exact rational checks and `python3 checks/package.py --check` to verify the
archive and its declaration list. Lean compilation was deferred.
