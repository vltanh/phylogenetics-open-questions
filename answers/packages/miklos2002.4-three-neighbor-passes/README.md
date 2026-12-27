# Likelihood-improving three-neighbor passes under TKF91

The fixed-tree algorithm keeps a concrete word at each internal vertex and an ordered pair trace on each edge. At each three-neighbor star it maximizes the complete-data likelihood over the center word and all three incident traces. Outside words and traces stay fixed, and each strict improvement raises the global likelihood. A pass with no changes certifies a three-neighbor local optimum. [Manuscript](docs/paper.pdf) · [Original question](https://doi.org/10.1006/bulm.2002.0300)

The algorithm uses the Jensen–Hein three-star kernel with maximum-product decoding. A whole-gap involution permits scoring inward edges outward. The optimizer handles zero-neighbor center emissions without a fixed length cutoff. The result concerns complete data on a supplied tree. The global optimum and likelihoods marginalized over internal states are different objectives. [Formalization and verification scope](LEAN.md)

Run the synthetic reference checks from this directory.

~~~sh
python -B checks/verify.py
python -B checks/independent.py
python -B checks/package.py --check
sha256sum -c palomar-source.zip.sha256
~~~

[TeX](docs/paper.tex) · [Standalone source archive](palomar-source.zip)
