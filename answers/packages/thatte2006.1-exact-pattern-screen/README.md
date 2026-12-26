# Exact screening of TKF91 alignment proposals by projected homology

The mass of a leaf homology pattern is bounded by the mass of each restriction. Stationarity and rerooting give a single-branch law for a leaf pair, and a finite coefficient formula computes its exact pattern mass. Comparing those upper bounds to the original Metropolis threshold skips full likelihood evaluations on some rejections and preserves every acceptance decision.

The reference implementation takes canonical leaf homology classes, rational model probabilities and a callback for an exact candidate likelihood. An optional substitution cap uses per-class symbol marginals. The paired tests use the same lazily generated uniform variate. The examples are synthetic.

```sh
python3 -B checks/verify.py
python3 -B checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

Lean proves mass projection, emission products, pointwise acceptance and detailed balance, and the block coefficient and reversal formulas. The manuscript gives their connection to the full TKF91 history law, the population proposal construction and complexity. [Paper](docs/paper.pdf) · [Source audit](docs/SOURCES.md) · [Lean](lean/PatternScreen/Results.lean) · [Archive](submission/palomar-submission.tar.gz)
