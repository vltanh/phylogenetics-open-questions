# A Euclidean mixed-branch-repulsion phase diagram

**Partial — catalogue question `matsen2007.2`.** This directory gives a complete
topology classification for a three-parameter CFN mixture family in a uniform
contrast range, and a practical certificate beyond that range. The metric is
ordinary Euclidean distance between **all 16 site-pattern probabilities**.
Every competing tree may have five arbitrary edge parameters, including
boundary limits.

The [paper](docs/paper.pdf) and [Lean sources](lean/EuclideanRepulsion) are
automated research drafts. The mathematics and source correspondence were
reviewed by separate agents; Lean was **not compiled or kernel checked**.
No human review, author endorsement, Palomar submission, or acceptance is
claimed. See [VERIFICATION.md](VERIFICATION.md) for the precise checks.

## Result and usable algorithm

Take an equally weighted mixture on `12|34` with pendant fidelities
`(r,s,r,s)` and `(s,r,s,r)`, and common internal fidelity `u`, where
`0 < r,s,u < 1`. Set

\[
A=rs,\qquad B=\frac{u(r^2+s^2)}2,\qquad C=urs,\qquad D=A^2.
\]

If `r²+s² < 3rs`, the globally nearest unmixed CFN topology is:

| Internal fidelity | Minimizing topology |
| --- | --- |
| `u < 2rs/(r²+s²)` | `12|34` only |
| `u = 2rs/(r²+s²)` | Exactly `12|34` and `13|24` |
| `u > 2rs/(r²+s²)` | `13|24` only |

The optimum has all four pendant fidelities equal to `sqrt(v)` and internal
fidelity `w/v`. For `B ≤ A`, take `v=A` and `w=(B+C)/2`. For `B ≥ A`, take
`w=(A+C)/2` and the unique nonnegative solution of
`v³+(1−A²)v=B`. All fitted edges have strictly positive finite lengths.
The result is global: symmetry of the fit is proved, rather than imposed
on the optimization.

Without the contrast restriction, the same conclusion is certified whenever
the candidate's moment loss `W` is less than `C²/2`. Inconclusive inputs are
reported honestly. The program uses exact rational comparisons and a
monotone cubic bisection, with no multivariate optimizer:

```sh
python3 checks/classify.py 4/5 2/5 124587/128000
```

This example certifies the wrong topology `13|24`, with `v=3/8` and
`w=252587/800000`. Its ordinary Euclidean distance to the nearest tree is
positive. An exact robustness bound proves that **every probability vector
within distance `1/1000` of the source still prefers that fitted `13|24`
tree to every tree on either other topology**. The program also computes
a stronger rational lower bound for this radius, approximately `0.00137143`.
Thus the conclusion persists under sufficiently small changes of mixture
weights and independent branch lengths.

## What is new, and what was already answered

Matsen and Steel [2007](https://doi.org/10.1080/10635150701627304) already
proved exact mimicry of another topology. Štefankovič and Vigoda
[2007](https://doi.org/10.1089/cmb.2006.0126) already used the alternating
pendant construction, up to relabelling, for likelihood inconsistency and
nonidentifiability. Existence of misleading mixtures, this source
construction, and its elementary pairwise threshold are **prior work**.

The proposed contribution is the explicit **global full-distribution
Euclidean phase theorem**, a proof covering all asymmetric competitors,
the cubic optimal fit, the data-dependent extension, and the explicit
two-rival perturbation certificate. Closest-tree results using a
logarithmic edge spectrum concern a different metric. The bounded audit
found no previous proof of this precise result; it does not establish
exhaustive historical priority. Full details and searched scope are in
[PRIOR_WORK.md](PRIOR_WORK.md).

The unrestricted parameter region in the original question remains open
here. Arbitrary weights and pendant configurations, cases where the
certificate fails, four-state models, and likelihood/KL fitting are not
classified. The robustness theorem supplies open neighborhoods, not a
complete solution of those larger families.

## Proof structure

The literal hidden-state CFN formula reduces the squared probability
distance to the sum of seven squared moment errors, divided by 16. A
low-loss pair can be replaced by equal coordinates at its geometric mean
without increasing loss. All three coordinate pairs can be equalized
simultaneously while preserving the fourth-order moment. The resulting
two-variable objective has an exact completed-square identity, and
switching the largest target into the within-cherry position decreases
the score. A small explicit candidate loss forces every relevant
asymmetric challenger into the reduction's valid region.

The robustness proof adds an explicit positive lower bound for both losing
topologies, including boundary trees. A metric triangle inequality turns
that bound into a full probability-space noise radius.

## Verification and submission package

```sh
python3 checks/verify.py
python3 checks/static_check.py
python3 checks/build_package.py
```

The first command performs independent exact arithmetic checks. The second
compares all 22 library/Challenge/Solution signatures, checks the canonical
definitions import and dependency pins, and scans for proof admissions.
Neither command elaborates Lean. The final command reproducibly creates
[`submission.zip`](submission.zip), [`MANIFEST.sha256`](MANIFEST.sha256),
and [`submission.sha256`](submission.sha256).

The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`.
The [Palomar directory](lean/palomar/EuclideanRepulsion) contains Challenge,
Solution, comparator configuration, and v0.4 formalization metadata.
[SUBMISSION.md](SUBMISSION.md) records the paths, optional subsequent Lean
checks, status, and scope. The project path is
`matsen2007.2-euclidean-repulsion/lean`.

## Contents

| Path | Purpose |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Six-page self-contained draft paper |
| `lean/EuclideanRepulsion/Defs.lean` | Canonical model and theorem definitions |
| `Model.lean` | Pruning formula, mixture moments, Parseval, legal fit |
| `Projection.lean` | Global equalization and projection certificate |
| `Main.lean` | Phase theorem, threshold, extension, exact example |
| `Robustness.lean` | Both-rival gap, rational bounds, perturbation lemma |
| `checks/classify.py` | Exact rational certificate algorithm |
| `checks/verify.py` | Independent finite arithmetic checks |
| `checks/static_check.py` | Uncompiled statement and package audit |
| `checks/build_package.py` | Deterministic archive and hashes |

Automated research draft by OpenAI Codex; human review pending. The
source authors were not contacted. Apache-2.0; see [LICENSE](LICENSE).
