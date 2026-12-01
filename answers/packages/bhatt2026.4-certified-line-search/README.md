# Exact proportional least-squares search along tropical tree segments

**Question:** `bhatt2026.4`. **Result status: Partial.**

This package gives an exact optimization subroutine for the distance-shape objective in
[Bhatt et al. (2026), Section 3](https://doi.org/10.1007/s11538-026-01773-6): choose the
best point on a specified tropical segment after fitting a positive multiplicative scale.
It does not solve global inference over all tree topologies or construct an exact posterior sampler.

## Result

For `m` distance coordinates, positive endpoints, nonnegative weights with positive total,
and nonnegative observations, sorting the tropical breakpoints and maintaining five sums
finds the global segment optimum in **O(m log m) arithmetic operations and comparisons**.
Rational input produces a rational parameter, scale, loss, and independently checkable
whole-interval certificate. Zero weights, tied breakpoints, constant pieces, and singleton
segments are included. When all weighted observations are zero, the implementation reports
the nonnegative-scale optimum `scale = 0`; for a strictly positive-scale convention this is
only the infimum, as the paper states explicitly.

Two paths are supported:

- The raw positive representative `max(u + t, v)` used to parameterize a tropical segment.
- For endpoints with the same physical diameter, `max(u + t, v) - max(0,t)`. This path
  stays positive, retains that diameter, and has exactly the two physical input trees as endpoints.

Both preserve the ultrametric three-point constraints. The paper distinguishes multiplicative
scale from additive tropical projectivization: for observations `(1,2,2)`, the profiled loss
is zero at that vector and `1/11` at its additive shift `(2,3,3)`.

The core interval calculation is

```
R(t) = (a*t + b)^2 / (c*t^2 + 2*d*t + e).
```

Its maximum occurs at a cell endpoint or at `(b*d-a*e)/(a*d-b*c)` when defined and inside
the cell. A quadratic nonnegativity certificate proves optimality over every real point
of every cell. Testing only tropical breakpoints is insufficient: the included four-taxon
example has an optimum at `t = -20/43`, scale `86/109`, and positive loss `16/109`.

## Prior work and verification

[PRIOR_WORK.md](PRIOR_WORK.md) credits classical variable projection, tropical segment
geometry, tropical gradient descent, exact tropical Fréchet-mean optimization, and known
hardness of global least-squares ultrametric fitting. The proposed contribution is the
specific exact proportional-loss line search, incremental implementation, and certificate.
Novelty has not been independently certified.

[REPOSITORY_AUDIT.md](REPOSITORY_AUDIT.md) records the complete repository history/PR screening.
Older tropical questions already approached in the repository were excluded. The selection
does not assert that a 2026 question is longstanding; the older untouched Grassmannian
classification question has a much larger unresolved scope.

**Lean status: source-reviewed and uncompiled.** The paper's algebraic and analytic core
has 34 independent Challenge/Solution targets, with literal definitions and signatures.
The library and Solution have no intentional proof holes or added axioms. This is a proof
draft: no elaboration, kernel verification, executed axiom audit, Comparator/NanoDa run,
independent human review, or Palomar submission is claimed.

The formal core covers weighted-loss reduction, positive-denominator/data dichotomy,
coordinate regimes and ultrametric preservation, exact finite interval candidates, and
certificate soundness. Classical graph realization of ultrametrics, automatic sorting of
the breakpoint partition, operation counting, and refinement of the Python implementation
are explicitly outside the formal core. See the manuscript's correspondence table.

Exact checks pass for **263 certificates**, **4,788 independent comparisons and ultrametric
checks**, and **1,006 rejected altered certificates**. These tests supplement the universal proofs.

## Files and reproduction

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean library](lean/TropicalLineSearch/Main.lean), [Challenge](lean/palomar/TropicalLineSearch/Challenge.lean),
  [Solution](lean/palomar/TropicalLineSearch/Solution.lean), Comparator and v0.4 metadata.
- [Exact solver](checks/solver.py), [independent checks](checks/verify.py), and [source audit](checks/audit.py).
- [Palomar instructions](SUBMISSION.md) and deterministic `palomar-submission.zip` with hashes.

Run from this directory:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py --check
python3 checks/solver.py
```

The first two solver input vectors use taxon-pair order `12,13,14,23,24,34`. The solver API
also accepts arbitrary positive coordinate vectors. The arithmetic-operation guarantee
does not treat large Fraction numerators and denominators as constant-cost bit operations.

## Next unresolved gates

The current physical point must be an endpoint to obtain monotonic improvement from a
move. A global convergence theorem for a specified family of moves and scalable global
optimality bounds remain open here. Exact posterior sampling requires a correct proposal
or transition kernel and is a separate task.

The-Anh Vu-Le directed this work. OpenAI Codex drafted the mathematics, implementation,
paper and Lean sources. No person has checked this draft. License: Apache-2.0.
