# Certified local realignment and rethreading for A-Bruijn alignment

**Question** `raphael2004.3`

This partial answer gives a score-certified ABA refinement loop for
supplied important-edge windows. Contract the exterior of a block,
aggregate fixed signed affinities between the exposed classes, and
score a proposed replacement by the classes it connects.
The gain is exact, including affinities involving residues outside
the windows. Strict gains yield a finite loop over the coordinate-labelled
quotient. A complete sweep of exact local optimizations provides a
local certificate.

When every exterior class meets the windows at most once, local
realignment is an ordinary grid dynamic program. With a single shared
exterior class, exact optimization is NP-complete for signed affinities,
even when all windows started at the same simple high-multiplicity
chain. Disjoint exterior supports also give a condition for safe
parallel updates. The code uses a small exact solver or accepts a
proposal callback.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Draft Lean scope](docs/FORMAL_SCOPE.md) and [standalone pinned Palomar source](submission/palomar-source.tar.gz)

From this directory run:

```sh
python3 checks/verify.py
python3 checks/package.py --check
```

Native ABA edge selection, MSLG cleaning and biological weight
calibration remain open. The signed objective,
its prototype and the exact results are documented in the paper.
The eight draft Lean proofs are explicitly unfinished. Compilation and
Comparator evaluation were deferred.
