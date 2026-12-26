# Sampling relaxed joins with calibrated topology support

Partial answer to [`evans2006.2`](../../../questions/evans2006.2.json). A global weight for a topology can be split between its eligible join histories. The sum of the weights of admissible completions after a prospective join is its local support. Drawing each join in proportion to this quantity preserves the supplied topology distribution on the reachable support.

For unrestricted joins on an explicit panel, two passes over each residual tree count the histories after every possible first join. The pass costs linear arithmetic per tree, extending the known total-history computation. This yields an exact panel algorithm using at most quadratic arithmetic per reference tree over the full run. There is a six-taxon example where uniform random joins give the three-cherry shape probability 1/5, while uniform topology weights give it 1/7.

The package contains the TeX and PDF draft, the source comparison, exact rational reference code, independent synthetic checks, draft Lean and standalone pinned Palomar sources. The unrestricted implementation and the mutual-minimum distance example can be reproduced with Python 3.10 or later.

```sh
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum --check SHA256SUMS)
```

The verifier checks 11,464 labelled trees, 28,926 first-join counts and 20,116 propagated history masses, and checks larger trees through 121 leaves. It also checks all 280 histories arising from 30 distance matrices. The state model retains parallel legal moves, rejects negative weights, and reports unreachable positive mass. Reliable data-derived weights and fast generic inference for the exact Clearcut eligibility rule remain open.

All eight Lean proof bodies are unfinished. The implementation and arithmetic complexity are in the paper and Python code. Lean and Comparator execution were deferred. The standalone archive pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
