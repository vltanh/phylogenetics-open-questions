# Sequence length for dyadic closure on level-1 networks under DNA substitution models

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Model and sources](RESEARCH.md)

The result for `frohn2026.1` gives a finite-sample bound under JC, K2P and K3P. The estimator uses balanced DNA character products to infer quartet profiles and closes them under the dyadic rules of [Frohn et al.](https://doi.org/10.1007/s00026-026-00830-0). Mixed characters distinguish false bridge splits even when all the separate binary projections have star laws. The target collapses parallel two-cycles and triangles, leaves four-cycles unoriented and identifies hybrid positions on longer cycles.

For independent sites with independent inheritance, write $g_0$ for a lower bound on both parental weights and $[\ell,u]\subset(0,1)$ for bounds on nontrivial character fidelities. Incoming hybrid fidelities can reach one. Let $L\ge2$ bound cycle length and let $D$ bound the number of edges spanning any representative quartet in any switching. Theorem 15 gives success probability at least $1-\delta$ for

$$
k \ge \frac{648\log(128\binom n4/\delta)}
{g_0^2(1-g_0)^2\ell^{2D+2L-4}(1-u)^4}.
$$

The algorithm uses the input alignment and confidence level. Its length bound uses the network parameters. The model excludes incomplete lineage sorting.

## Run the estimator

From the package directory, run the following illustrative test with Python.

```sh
PYTHONPATH=code python3 - <<'PY'
from dna_dc import infer
rows = ["A"*16384]*2 + ["A"*10240 + "C"*2048 + "G"*2048 + "T"*2048]*2
print(infer(rows, delta=0.05))
PY
```

Use equal-length ungapped uppercase DNA strings in taxon order. A successful result contains the reduced graph and a complete profile table. The graph is encoded by its edge clusters away from taxon 0 and, for each cycle, an order of the incident leaf sets with a hybrid sector where identifiable. In each profile the stored pairing is displayed for a bridge and omitted for a cycle. An inconclusive or conflicting prefix gives `None`. The Python implementation uses floating-point logarithms and exhaustive inference rules for small inputs.

The [binary estimator](code/calibrate.py) implements the local CFN tests in the paper. The original distance-gap classifier can fail strictly at the population level. A separate full-law collision precludes universal reconstruction under CFN even with arbitrarily long alignments.

See [status](STATUS.md) for the review scope and [local proof checks](SUBMISSION.md) for the Lean and Comparator entry points.
