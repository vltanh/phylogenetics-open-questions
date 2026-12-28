# A four-split obstruction to metric realization by Algorithm A2

A permitted greedy minimum partition in [Phipps and Bereg’s Algorithm A2](https://doi.org/10.1109/TCBB.2011.109) returns a distance that exceeds the target by twice the least of three prescribed split weights. A different minimum partition realizes the same input. The manuscript also gives an exact test for an inscribed union and proves a sufficient condition based on keeping each original gap intact.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact Python replay](checks/verify.py) for the two partitions, the min-plus formula, and the intact-gap condition on small systems
- [Lean witness](lean/CoopInscription/Main.lean), [proof scope](docs/REPORT.md), and [standalone Palomar source](submission/palomar-submission.tar.gz)
- [Credits](docs/CREDITS.md)

The statement concerns the published procedure. The Java release’s tie-breaking remains untested.

With Python 3.11 or later and the pinned Lean toolchain:

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
(cd submission && sha256sum -c SHA256SUMS)
```
