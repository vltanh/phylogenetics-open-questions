# Expected and robust scoring for twilight-zone pairwise alignment outputs

**Question** `vanwalle2004.2`

This partial answer gives an exact optimizer for the
reference-length weighted developer and modeler scores used by
Align-m. It works on the native representation of one monotone
alignment per sequence pair. For fixed output size, coefficients
under a joint reference model give an additive objective and a
sparse dynamic program. The same method finds the best lower
bound on gain over a named baseline when the coefficients are
known only through simultaneous uncertainty intervals.

The guarantee concerns the specified weighted scalar score and
valid model or interval information. It accounts for random
reference lengths and stratum memberships even when
references are dependent. The original benchmark comparison is
audited alongside pooled results on SABmark 1.63 and later
benchmark studies. Biological calibration and new empirical
twilight-zone gains remain open.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Draft Lean scope](docs/FORMAL_SCOPE.md) and [standalone pinned Palomar source](submission/palomar-source.tar.gz)

Run the exact finite checks from this package directory.

```sh
python3 checks/verify.py
python3 checks/package.py --check
```

The pinned sources identify eight unfinished Lean proofs.
Lean compilation and Comparator were deferred.
