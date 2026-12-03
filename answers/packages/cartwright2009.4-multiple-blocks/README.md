# Directional block likelihood for multiple unaligned sequences

This package answers a restricted form of cartwright2009.4. It extends the
oriented two-leaf block model to any fixed rooted tree. It includes separate
insertion and deletion mechanisms, an exact unaligned string likelihood and
two parameter-identification regimes. The continuous-time version allows
whole-block immigration and deletion and is invariant to edge subdivision.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md), [formal scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)
- [Draft Lean](lean/) and [pinned standalone Palomar source](submission/palomar-source.tar.gz)

Run python3 checks/verify.py for 90 rational likelihood comparisons and
two inversion regimes. Run python3 checks/verify_poisson.py for the
high-precision analytic and subdivision checks. Run
python3 checks/package.py --check to check the archive and declarations.
The prefix grid grows exponentially with the number of leaves. Lean
compilation was deferred.
