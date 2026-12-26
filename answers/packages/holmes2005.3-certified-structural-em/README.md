# Certified structural EM for TKF91 trees and indel rates

This package gives a partial answer to holmes2005.3. It couples a
likelihood-increasing local topology step on unaligned strings to a
stationary-root indel-rate update. The topology certificate bounds every
omitted ancestral string. A cheaper length-only pruning calculation
tightens the bound. Global maximization and long-sequence scaling remain
open.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md), [formal scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)
- [Draft Lean](lean/) and [pinned Palomar source](submission/palomar-source.tar.gz)

Run python3 checks/verify.py for the rational quartet topology and rate certificates, exact
finite marginals and independent high-precision rate checks. Run
python3 checks/package.py --check for the archive check. Lean compilation
was deferred.
