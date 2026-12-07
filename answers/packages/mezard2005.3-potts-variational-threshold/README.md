# A reversal of the Potts variational threshold ordering

[Catalogue question mezard2005.3](../../../questions/mezard2005.3.json) compares the Potts reconstruction threshold with the threshold for negative complexity over consistent trial laws. For five states on the binary tree, reconstruction extends past Kesten–Stigum and ends by noise $33/125$. A full-support two-posterior law with uniform barycenter gives negative complexity at noise $4/15$. The manuscript proves a general lower comparison with Kesten–Stigum and gives further examples of the strict reversal.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [primary sources](docs/SOURCES.md)
- [Rational certificate checker](checks/verify.py) and [independent channel-matrix check](checks/independent.py), both runnable with Python
- [Lean coverage](docs/FORMALIZATION.md), [Palomar metadata](lean/palomar/PottsVariational/formalization.yaml) and [Comparator configuration](lean/palomar/PottsVariational/comparator.json)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)
