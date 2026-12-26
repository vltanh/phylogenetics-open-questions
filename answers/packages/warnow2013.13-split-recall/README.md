# Site lower bounds for recovering a fixed fraction of splits

Partial answer to [warnow2013.13](../../../questions/warnow2013.13.json). The target is a fixed positive fraction of the true nontrivial bipartitions of the full label set. A randomized estimator may report any set of at most \(n-3\) splits. Its success probability must be at least \(2/3\) on every tree in the class.

For homogeneous Cavender–Farris–Neyman (CFN) sites write \(\lambda=2\theta^2\), where \(\theta\) is the common edge correlation. The disclosed family fixes the shape, the channel and the possible positions of paired label blocks. Its depth parameter \(h\) satisfies \(2^h\asymp n\).

| Regime | Disclosed family | All binary trees |
|---|---|---|
| \(\lambda<1\) | \(\Theta(n^{\log_2(1/\lambda)})\) | The same polynomial lower bound |
| \(\lambda=1\) | \(\Theta(\log n)\) | Logarithmic lower bound |
| \(\lambda>1\) | \(\Theta(1)\) | \(\Theta(\log n)\) using a published full-reconstruction theorem |

The disclosed-family estimator recovers the entire tree. The [paper](docs/paper.pdf) also gives a stationary-channel lower bound and a finite counting argument for arbitrary observation laws. The unrestricted long-branch exponent, critical order and requirements for models richer than General Markov remain unresolved here.

[TeX](docs/paper.tex) · [Proof guide](docs/REPORT.md) · [Source guide](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

## Reproduction

Use Python 3.10 or later and the [pinned Lean toolchain](lean/lean-toolchain). Run from the package directory.

```sh
sha256sum -c MANIFEST.sha256
python3 checks/package.py
python3 checks/verify.py
python3 lean/scripts/sync.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
```

The [finite checker](checks/verify.py) uses standard-library Python. The [Challenge](lean/palomar/SplitRecall/Challenge.lean) contains statement placeholders and imports [definitions](lean/SplitRecall/Defs.lean) shared with the proofs. The [Solution](lean/palomar/SplitRecall/Solution.lean), [Comparator configuration](lean/palomar/SplitRecall/comparator.json) and [metadata](lean/palomar/SplitRecall/formalization.yaml) specify the formal targets.
