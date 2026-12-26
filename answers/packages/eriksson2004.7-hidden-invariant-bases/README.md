# Invariants with hidden vertices in the homogeneous binary tree model

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof scope](docs/CREDITS.md) · [Standalone source](submission/source.tar.gz)

The procedure computes the polynomial invariant ideal for any rooted tree and any observed vertex subset. The binary transition entries are independent and shared across edges. The root is uniform, with its common factor omitted in the coordinate map. A degree-wise mode computes an exact nullspace basis. The generator mode removes linear dependencies and uses Gröbner elimination on the remaining observed coordinates and the shared parameters.

Use the dependencies pinned in [requirements.txt](checks/requirements.txt), then run the relevant command.

```sh
python checks/invariants.py --parents 0 0 --observed 1 2
python checks/invariants.py --parents 0 0 1 1 2 2 --observed 3 4 5 6 --degree 2
python checks/verify.py
```

The first command gives the hidden-root cherry relation `p10 - p01`. The second computes the complete space of quadrics on the balanced quartet. Omitting `--degree` requests a full generating set. Gröbner elimination can be expensive.

Lean verifies the direct polynomial degree, nonvanishing and coefficient bound, the coefficient kernel, degree separation, compressed graph elimination, independent child-sum factorization and vanishing of the example generators. The manuscript proves equality of reverse pruning with explicit assignment sums and treats Gröbner basis extraction and exact example ideals.

The Hankel minors give the full hidden-root star ideal after identifying coordinates by the number of ones. Edge flattening minors supply invariants on binary trees. [Raicu](https://doi.org/10.4310/MRL.2013.v20.n4.a10), [Allman and Rhodes](https://doi.org/10.1016/j.aam.2006.10.002)
