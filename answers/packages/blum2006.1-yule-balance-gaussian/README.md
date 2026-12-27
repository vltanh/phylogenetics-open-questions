# Gaussian Yule balance scores by contraction

A bounded-toll contraction argument lets the root toll depend on the realized daughter trees. It gives a joint nondegenerate Gaussian limit for the Yule B1 and Fusco–Cronk scores, including the ordinary tree mean and both Purvis corrections. Equal-size, equal-height fringe replacements establish positive definiteness.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source scope](docs/SOURCES.md) and [Lean scope](docs/FORMAL_SCOPE.md)
- [Exact checks](checks/verify.py) and [uniform-leaf growth oracle](checks/oracle.py)
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

~~~sh
python -B checks/verify.py
python -B checks/oracle.py
python -B checks/package_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
~~~
