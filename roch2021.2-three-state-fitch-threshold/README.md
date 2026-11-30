# Uniform three-state Fitch reconstruction above an algebraic threshold

**Catalogue question:** `roch2021.2`

**Original question: Partial.**

**Three-state equal-edge reconstruction theorem: Claimed.**

**Lean status:** source-reviewed, uncompiled proof draft.

On complete rooted binary trees of every height, ordinary Fitch reconstruction
with uniform root tie breaking has accuracy bounded uniformly above `1/3` when
the common edge channel has retention

```
theta > theta_star = 0.762400284233...
```

The channel copies its parent state with probability `theta` and otherwise draws
one of three states uniformly. Its conservation probability is
`q = (1 + 2 theta)/3`, so the sufficient condition is equivalently
`q > 0.841600189488...`. For each fixed channel satisfying this condition there
is a positive constant `eta` such that every height, including zero, has
accuracy at least `1/3 + eta`.

The boundary is defined algebraically, not by rounded decimals. Let `r` be the
nonnegative root of `2r^3 + 3r^2 + r - 2 = 0`, and let `1/2 < w < 1` satisfy
`w^2 + (1+r)w - (1+r) = 0`. Then

```
kappa = 2(3 + r - 2r^2 + w)/(5 + 2r - 2r^2)
theta_star = 1/kappa.
```

## What the proof adds

The general multistate recurrence and numerical complete-tree thresholds were
already studied by [Yang et al. (2011)](https://doi.org/10.1186/1471-2105-12-18).
[Roch and Wang (2021)](https://doi.org/10.1214/21-ECP423) proposed extending their
fixed-point instability approach beyond two states. This draft gives an exact
algebraic three-state value and the argument connecting that instability to a
uniform positive accuracy advantage for exact leaf observations.

The proof derives the recurrence from all seven nonempty Fitch sets, establishes
an invariant region, proves uniform attraction of the zero-signal subsystem,
and controls finite perturbations. A scalar barrier then gives a positive lower
bound at every height. The persistence conclusion is proved for the actual
leaf-generated orbit; it is not an assumed hypothesis of the main theorem.

This is a sufficient reconstruction theorem. The critical case, behavior below
the displayed boundary, convergence of the informative orbit, other alphabet
sizes, unequal edges, and arbitrary cutsets remain outside this result.

## Package

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean project](lean/), with literal finite probability laws and proof drafts.
- [Independent Palomar Challenge and Solution](lean/palomar/ThreeStateFitch/),
  containing 21 paired targets, Comparator configuration, and v0.4 metadata.
- [Paper/Lean coverage](COVERAGE.md), [verification record](VERIFICATION.md),
  [status](STATUS.md), and [submission instructions](SUBMISSION.md).
- [Repository selection audit](docs/SELECTION_AUDIT.md), [primary-source review](docs/SOURCE_REVIEW.md),
  and [research log](docs/RESEARCH_LOG.md).
- [Exact check program](checks/verify.py) and [recorded results](checks/results.json).
- `submission.zip`, `submission.sha256`, and `checks/artifact_manifest.json`:
  reproducible submission archive and integrity records.

From this directory, with Python 3 and the pinned check dependencies available:

```bash
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
python3 checks/make_submission.py
python3 checks/check_package.py
```

The recorded run passed 19 symbolic identity families, 4,850 exact rational
message/channel cases from 970 physical laws, 198 contraction-factor cases,
and 4,434 independently enumerated hidden-state histories. Rational interval
arithmetic also encloses the algebraic threshold. These checks support the
unrestricted written proof; they do not establish Lean elaboration.

Lean and Mathlib are pinned to `v4.37.0-rc1`. No Lean compilation, kernel replay,
executed axiom audit, Comparator, NanoDa, external submission, or acceptance is
claimed. The package contains reviewed proof source and is ready for those
subsequent checks.
