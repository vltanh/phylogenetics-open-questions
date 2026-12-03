# Quartet-guided search and a finite stopping audit

This package gives a partial answer to fleissner2005.2. It keeps the
original joint TKF2 score, corrects the local annealed proposal for
asymmetry, and saves some score-factor evaluations by exact prefix
rejection. A separate frozen-menu audit bounds the chance of missing
improving proposals despite adaptive quartet ranking.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md), [formal scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)
- [Draft Lean](lean/) and [pinned Palomar source](submission/palomar-source.tar.gz)

Run python3 checks/verify.py for the rational proposal, prefix and stopping
checks. Run python3 checks/package.py --check for the archive verification.
The prototype takes proposal probabilities and score-factor callbacks as
inputs. Native ALIFRITZ integration and wall-clock measurements on its
datasets remain open.
