# Simultaneous posterior guarantees for multiple-alignment decisions

Partial answer to [durand1996.4](../../../questions/durand1996.4.json). The [paper](docs/paper.pdf) proves that every infeasible set of signed residue-pair decisions on k ordered rows has an infeasible subset of size at most k. All decisions with posterior confidence strictly greater than 1−1/k can therefore be realized at once. This threshold is sharp. [Source audit](docs/sources.md)

The paper uses a joint posterior under a published insertion, deletion and substitution model as a concrete example. The criterion certifies reported matches and nonmatches, including every fixed-factor near optimizer for sufficiently many rows. Realized error on these calls converges under calibrated posteriors and summable thresholds. The result gives no coverage guarantee for the reported calls or general full-alignment consistency.

The Python 3.10+ reference takes exact finite posterior draws or exact marginals and produces an ordinary display satisfying the confident decisions. It uses the standard library. It does not fit an evolutionary model itself.

```sh
python scripts/posterior_agreement.py
python checks/verify.py
```

The checker exhausts small constraint families, tests the cyclic sharpness construction, and checks exact posterior loss differences. [Recorded results](checks/results.json)

The [Palomar source archive](palomar-source.zip) includes TeX and PDF, reference and checks, pinned Lean, Challenge and Solution, and Comparator configuration. Eleven Lean proofs remain unfinished. The asymptotic draft uses the calibrated unconditional tail bound as input. Lean compilation and Comparator execution were deferred.
