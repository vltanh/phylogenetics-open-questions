# Exact screening of TKF91 alignment proposals by projected homology

Draft answer to [`thatte2006.1`](../../../questions/thatte2006.1.json). The mass of any leaf homology pattern is at most the mass of each chosen restriction. Thatte's root invariance reduces pairs to their path length, and a coefficient formula gives a linear-arithmetic pair-pattern evaluator. We use upper bounds from these projections to skip full candidate likelihood calculations and exactly preserve standard Metropolis–Hastings decisions.

The paper gives a valid fixed-tree proposal and a substitution marginal bound, which is optional. The implementation uses canonical leaf homology classes, not ordered displays. An exact full-likelihood callback supplies values when the screen cannot reject. The bundled small-star evaluator and checks are exact rational examples.

```sh
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum --check SHA256SUMS)
```

The checks cover 3,692 pair patterns, 210 star pattern bounds, 560 star emission caps and 56,320 coupled acceptance decisions. Those checks avoided 784 full candidate scores. A close-tip synthetic move is certified rejected with probability above 99.9% before exact evaluation. This does not claim a general speedup or change in per-transition mixing.

The TeX/PDF, Python and standalone pinned Palomar project are included. Eight Lean proofs remain unfinished. Lean and Comparator execution were deferred.
