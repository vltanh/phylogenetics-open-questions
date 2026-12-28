# Certified alternate super-quartet trees

Catalogue question `wang2007-global.2` asks for an ambiguity mechanism for
super-quartet merging. A single linear program tests an entire merge prefix
under positive likelihood boxes. Enumerating feasible prefixes yields every
output compatible with those boxes and can certify a unique output. One
synthetic example needs comparison constraints from multiple steps. A second
profiles every five-leaf topology on a finite likelihood grid and shows how an alternate branch recovers the best one.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and statement audit](docs/statement-map.md)
- [Exact small-instance checker](checks/verify.py) and [independent oracle](checks/verify_independent.py)
- [Lean proofs](lean/SuperquartetAmbiguity/Main.lean)
- [Palomar v0.4 metadata](lean/palomar/SuperquartetAmbiguity/formalization.yaml)
- [Standalone sources](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The reference search uses Fourier–Motzkin elimination on rational data.
The independent oracle checks competing histories with polygon vertices and
profiles the finite-grid likelihoods by exact edge-flip convolution.
For larger inputs, the paper gives a linear program for each prefix.
Worst-case enumeration has superexponentially many distinct outputs.
The interval model leaves statistical calibration and whole-tree likelihood
optimization outside the certificate.

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Lean verifies normalization geometry, row and aggregate corner extrema,
joint prefix feasibility and equivalence of output sets for supplied legal
histories and a terminal topology map. It also verifies the cherry-score
comparison and the fixed-constant six-leaf exclusion. The topology
construction, tree count and finite likelihood-grid example are supplied by
the manuscript and executable checks.
