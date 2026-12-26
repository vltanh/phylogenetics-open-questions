# Mutual contiguity of fixed-word count laws under TKF91

The observation consists of the labelled counts of all overlapping words of a fixed length, together with the root and leaf lengths. The draft proves mutual contiguity for shared deterministic root lengths and matched tip depths, and for a geometric equilibrium root with positive rates approaching criticality. The equilibrium comparison allows unmatched tip depths. At convergent rates the total variation limit compares finite boundary divergences and Gaussian word-count fluctuations.

Fan, Legried and Roch pose the TKF91 question in [Section 4 of their 2022 paper](https://doi.org/10.1214/22-AAP1805). Their [length-only theorem](https://doi.org/10.1007/s11538-020-00801-3) concerns the distance between contemporaneous tips. The [global word spectra draft](https://github.com/vltanh/phylogenetics-open-questions/pull/209) gives a related positive-overlap argument using buffered triples.

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex) and [source scope](docs/SOURCES.md)
- [Exact word and length checks](checks/verify.py), [finite limit ingredients](checks/verify_limit.py) and [flow recovery oracle](checks/oracle.py)
- [Lean scope](LEAN.md), [standalone archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

```sh
python3 -B checks/verify.py
python3 -B checks/verify_limit.py
python3 -B checks/oracle.py
python3 -B checks/build_archive.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
