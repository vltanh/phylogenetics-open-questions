# Extremal unranked, unlabeled binary perfect phylogenies

For a cherry with sample size \(n\ge2\), the largest number of compatible tree shapes is \(W_{n-1}\), where \(W_j\) is the Wedderburn–Etherington number. Splitting off a singleton always attains the maximum. The split \((2,2)\) is the only additional tie.

For a fixed fully binary skeleton with \(k\) tips and sample size \(n\ge k\), the largest number is \(W_{n-k+1}\). The maximizing assignments place all excess samples on one tip, or place weight two on each of two tips and weight one on every other tip. Tip orders and child exchanges represent the same unweighted skeleton.

[Manuscript](docs/paper.pdf) · [Source and Lean correspondence](docs/REPORT.md) · [Published compatibility formulas](https://doi.org/10.1007/s00285-022-01748-w)

## Reproduce

Run `python checks/verify.py` for exact integer counts, graft injections and direct expansion of weighted skeletons. Run `python checks/check_collapse.py` for the independent compatibility oracle based on collapsing cherries and the tallest-branch recovery check.

From `lean/`, build the project and audit the Solution.

```sh
lake build
lake env lean scripts/Audit.lean
```

The Comparator configuration is `palomar/CherryExtrema/comparator.json`. NanoDa and verified Con-Ron use the binaries from the pinned toolchain. The standalone archive contains the manifest, Lean sources, manuscript and Python checks. Verify the internal `SHA256SUMS` after extraction and run the Lean commands at the extracted project root.

Generate the archive and detached check with `python scripts/pack.py`.
