# Three-state Fitch reconstruction below the linear instability boundary

**Catalogue question:** `roch2021.2`

**Original question: Partial. Restricted theorems: Claimed.**

**Lean:** mathematically and source-reviewed, uncompiled proof draft.

The strengthened result proves ordinary Fitch reconstruction succeeds uniformly
over every complete binary-tree height whenever the common edge retention is

```
theta >= 19/25 = 0.76,
```

or equivalently the conservation probability is `q >= 21/25 = 0.84`. The
channel copies its parent state with probability `theta` and otherwise draws
one of three states uniformly. Leaves are observed exactly and root ties are
broken uniformly.

On the whole interval `19/25 <= theta <= 61/80`, the bound is explicit:
**accuracy is at least 9/20 = 45% at every height**, versus a chance level of 1/3.
A 117-frame exact rational certificate proves entry into and preservation of a
parameter-dependent region. It checks the actual recurrence; it assumes no
limiting orbit or convergence.

The earlier algebraic linear-instability boundary is
`theta_star =0.762400284233...`. The certified interval contains that point
and extends below it. Thus **linear instability is not necessary**: the
left endpoint satisfies `theta*kappa<1` while retaining the explicit accuracy
advantage. The same bound resolves the old linear critical equality case.
The true global phase transition is still not identified.

## What the proof adds

[Yang et al. (2011)](https://doi.org/10.1186/1471-2105-12-18) already studied the
multistate recurrence and numerical thresholds.
[Roch and Wang (2021)](https://doi.org/10.1214/21-ECP423) proposed extending their
fixed-point method beyond two states. The first part of this draft proves an
exact algebraic sufficient condition using the literal seven-set law, an
invariant region, uniform blind attraction and a persistence argument.

The continuation adds the exact rational interval certificate. It covers all
real parameters in the interval and all natural heights, including zero.
Combining that theorem with the original strict-instability result gives the
simple sufficient condition `q>=0.84`; the explicit 45% bound is asserted only
on the certified parameter interval.

Unequal edges, arbitrary cutsets, other alphabets, convergence of the
informative orbit and the true sharp threshold remain outside the result.

## Deliverables

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean project](lean/), including the complete finite-law bridge and polynomial
  certificate soundness proof.
- [Independent Palomar Challenge and Solution](lean/palomar/ThreeStateFitch/):
  26 paired targets, Comparator configuration and official v0.4 metadata.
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

The initial exact checks cover 19 symbolic identity families, 4,850 rational
law/channel cases, 198 contraction cases and 4,434 full hidden-state assignments.
The continuation checks 117 frames, 468 coordinate transitions, 32 inverse-matrix
identities and 117 accuracy inequalities using exact fractions.

Lean and Mathlib are pinned to `v4.37.0-rc1`. No compilation, kernel replay,
executed axiom audit, Comparator, NanoDa, external Palomar submission or
acceptance is claimed. The package contains reviewed proof source prepared
for those subsequent checks.
