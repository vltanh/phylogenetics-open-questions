# Certifying global binary phylogenetic likelihood near an exact fit

Answer package for [chor2000-likelihood.6](../../../questions/chor2000-likelihood.6.json). The [paper](docs/paper.pdf) gives a deterministic sufficient test for a unique global maximum of binary CFN likelihood over both unrooted topology and edge fidelities. Every resolved tree with strictly interior edges has an open neighborhood of exact-fit pattern frequencies where this approach works, including off-model data at four or more leaves. [Source audit](docs/sources.md)

The test uses the ordinary complete binary alignment likelihood with a common edge vector, a uniform root and no molecular clock. It checks all topologies in one set of inequalities between quartet pair products. It then fits the surviving branches on a box with certified curvature. This is a sufficient class. Rejected inputs may still have unique or easily fitted maxima.

The Python 3.10+ reference accepts a mapping from full tuples of spins `-1,+1` to nonnegative integer counts or exact rational weights. It combines complementary patterns automatically. Use leaves numbered from zero. The first call obtains a dyadic centre from the empirical correlations, and the second evaluates the certificate against the full pattern likelihood.

```python
from fractions import Fraction
from cfn_certificate import candidate_from_moments, certify, fit

tree, centre = candidate_from_moments(counts, size=4, bits=40)
certificate = certify(tree, centre, counts)
fidelities, error_bound, iterations = fit(certificate, Fraction(1, 10**12))
```

Set `PYTHONPATH=scripts` when using these imports from the package directory. A failed sufficient test raises a value error. The returned bound is for log likelihood per site. Multiply it by the site count to bound the total log-likelihood error.

```sh
python checks/verify.py
```

The exact checker compares pruning and derivatives with direct ancestor
enumeration. It replays interior exact fits and an off-model quartet with
the same pair correlations as its reference. [Recorded results](checks/results.json)

The [standalone source archive](palomar-source.zip) provides the Lean project,
Challenge and Solution, Comparator configuration, manuscript, code and checks.
Lean covers the finite divergence and correlation bounds, strict quartet
margin retention, localization in log distance, the curvature and value gap
inequalities, and the rounded contraction recurrence. The manuscript proves
tree uniqueness and full branch localization, the CFN Hessian bound, and
the global and open-neighborhood theorems.
