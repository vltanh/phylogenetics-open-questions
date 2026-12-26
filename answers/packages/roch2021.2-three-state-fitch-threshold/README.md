# Three-state Fitch reconstruction and decay to chance

**Partial result for roch2021.2.** For ordinary Fitch reconstruction on complete binary trees with the symmetric three-state channel, exact leaves and uniform ties, the accuracy advantage over $1/3$ is between zero and $2(9999/10000)^n$ at height $n$ for $0\le\theta\le1887/2500$. It is uniformly positive in height for $19/25\le\theta\le1$, with accuracy at least $9/20$ on $[19/25,61/80]$.

The results concern Fitch reconstruction on complete binary trees. They leave the interval between 0.7548 and 0.76, irregular cutsets, general edge assignments and other alphabets open. The negative result does not rule out other estimators.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves both bounds and the limit at low retention for the finite recursive tree law with constant retention. The rational contraction identity, trajectory from exact leaves and accuracy formula are part of the proofs. The observation about varying retention across levels is a manuscript consequence.

## Channel and estimator

On each edge the child copies the parent with probability `theta` and otherwise draws a uniform state. Thus the conservation probability is `(1+2 theta)/3`. Fitch reconstruction uses intersections when possible and unions otherwise. Ties at the root are broken uniformly.

## Accuracy bounds

- For `theta <= 1887/2500 = 0.7548` and nonnegative retention, a quadratic potential dominates half the singleton signal and contracts by a factor of at most `9999/10000`. The Lean proof and the independent checker verify an exact polynomial decomposition into nonnegative terms.
- For `theta >= 19/25 = 0.76` the advantage is positive uniformly in height. A rational enclosure tracks the leaf-generated trajectory up to an invariant region throughout `[19/25,61/80]`. It gives accuracy at least 45% in this interval, including the linear critical point near 0.762400284233.
- Above the linear instability value, attraction in the blind subsystem and the lower bound on recent signal transfer local growth to a positive margin at every height.

[Yang et al. (2011)](https://doi.org/10.1186/1471-2105-12-18) study the multistate recurrence and numerical thresholds. [Roch and Wang (2021)](https://doi.org/10.1214/21-ECP423) propose extending their fixed-point method beyond two states.

## Deliverables

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean project](lean/), including the complete finite-law bridge and polynomial
  certificate soundness proof.
- [Independent Palomar Challenge and Solution](lean/palomar/ThreeStateFitch/):
  paired targets, Comparator configuration and official v0.4 metadata.
- [Coverage](COVERAGE.md), [verification](VERIFICATION.md), [status](STATUS.md)
  and [submission instructions](SUBMISSION.md).
- [Selection audit](docs/SELECTION_AUDIT.md), [primary-source review](docs/SOURCE_REVIEW.md)
  and [research log](docs/RESEARCH_LOG.md).
- [Exact parameter certificate](checks/tube_certificate.json) and
  [standard-library-only verifier](checks/check_tube.py).
- `submission.zip`, `submission.sha256` and `checks/artifact_manifest.json`.

From this directory:

```bash
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 checks/check_tube.py
python3 lean/scripts/sync_tube_data.py --check
python3 lean/scripts/sync_submission.py --check
python3 checks/make_submission.py
python3 checks/check_package.py
```
