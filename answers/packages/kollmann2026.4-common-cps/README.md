# A displayed subtree can escape every minimal cherry-picking sequence

This package addresses `kollmann2026.4`. With the minimal-sequence convention of the covering-number problem, a four-leaf binary tree-child network with one reticulation has a displayed three-leaf tree that none of its minimal cherry-picking sequences reduces. Four leaves is sharp for binary counterexamples. A five-leaf witness is normal and sharp in its two reticulations. [Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md)

If ineffective pairs are permitted, any binary tree-child network and rooted binary tree on a subset of its labels have a common sequence. The manuscript proves this separately and gives the length bound $n+r+m-2$ for $n$ input leaves, $r$ reticulations and $m$ target leaves.

## Exact checks

```sh
python checks/verify.py
```

Python 3.10 or later is sufficient. The checker exhausts the complete minimal sequences of both witnesses, verifies the forced prefixes, and computes displayed trees independently by switching. It also checks the spine family, normal one-reticulation cases, and common sequences allowing ineffective picks.

## Lean and Palomar

Lean proves that the arc-count guard preserves every defined pick, proves completeness of the finite search for effective reductions, and excludes common minimal reductions for both explicit pairs. The manuscript proves display, the infinite family, sharpness, and the bound for sequences allowing ineffective picks. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`.

[Standalone source archive](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS) · [Pinned toolchain](lean/lean-toolchain) · [Dependency manifest](lean/lake-manifest.json) · [Palomar metadata](lean/palomar/CommonCps/formalization.yaml)

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question.
