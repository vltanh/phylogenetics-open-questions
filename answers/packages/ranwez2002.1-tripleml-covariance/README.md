# Covariance propagation for TripleML distances

This draft addresses catalogue question `ranwez2002.1`. It estimates the joint covariance of TripleML distances from shared full alignment columns. Each fit passes its influence on to later fits that use its estimated branch lengths. It gives covariance-aware additivity contrasts and minimum-variance quartet positivity weights for Weighbor.

The result assumes independent, identically distributed columns, interior regular local fits, and a fixed or locally stable agglomeration history. A five-taxon JC69 example checks the derivatives against complete refits and illustrates the contribution of earlier lengths. Topology accuracy, large-tree pruning and behavior at ties or boundary fits remain open. The reference implementation covers a fixed history.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Paper-to-Lean claim map](docs/CLAIM_MAP.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.zip.sha256)

From this directory, install the pinned Python dependencies and run the numerical check.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 python checks/verify.py
```

The synthetic fixture and seed are fixed. [Recorded results](checks/results.json) show a maximum derivative error of about `2.14e-8` across eight perturbations. For one downstream distance, the asymptotic variance of its square-root-sample-size-scaled error is about `0.896` when propagating the earlier fit and `0.853` when holding its branch lengths fixed.

Seven Lean proof bodies in [the draft library](lean/TripleCov/Core.lean) are unfinished. The seven Palomar challenge placeholders correspond to those targets. The Solution wrappers reference the unfinished library bodies. Lean, Comparator and NanoDa checks were deferred. The archive includes the pinned toolchain and Mathlib lockfile.

The-Anh Vu-Le directed the work. OpenAI Codex conducted the source review and drafted the mathematics, code and package. The source authors are credited in the paper.
