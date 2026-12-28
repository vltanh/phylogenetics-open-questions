# Mechanism-conditioned pairwise anchor scoring for single rearrangements

**Question** `darling2004.6`

This partial answer gives exact anchor scoring for supplied
single-event templates. In each template, an anchor sweep returns
both the optimum nonoverlapping chain and the total factor mass
over chains. Grouping cut positions by source anchor endpoints
accounts for all choices of at most three cuts without enumerating
individual positions of long unanchored intervals.

Under an exact coordinate model, reversed anchors pin an inversion's
center and give a complete interval of possible breakpoints. A direct
block swap admits two descriptions with the same full coordinate map,
so the identity of the moved block may remain ambiguous even when all
positions are anchored.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Draft Lean scope](docs/FORMAL_SCOPE.md) and [standalone pinned Palomar source](submission/palomar-source.tar.gz)

Run the rational score and cut-domain tests from this directory.

```sh
python3 checks/verify.py
python3 checks/package.py --check
```

Native progressiveMauve integration and biological calibration remain
open. The eight Lean proof targets are explicitly unfinished, with
compilation and Comparator deferred.
