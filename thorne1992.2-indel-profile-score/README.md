# Exact profiling of an indel-rate ratio in statistical alignment

**Partial — `thorne1992.2`. Source-reviewed, uncompiled Lean proof draft.**

Thorne, Kishino and Felsenstein (1992, Section 4.1) ask what happens when some
parameters are fixed instead of jointly maximizing the alignment likelihood.
This directory proves an exact positive result and a complementary obstruction
for the TKF91 boundary of their fragment model.

## Results

For **arbitrary finite input sequences**, let `N` be their total length. With a
freely fitted interior equal-input substitution parameter, every nonzero-likelihood
interior local maximum of the stationary TKF91 joint likelihood satisfies

`lambda / mu = N / (N + 2)`.

This widely used formula is prior work. The new proposed result is an exact
joint-likelihood justification, using a concrete rescaling of the full finite
word recurrence. Related input sequences are not treated as independent.
The proof supplies a corrective direction whenever the ratio is wrong, and the
prototype evaluates the likelihood change with a scalar polynomial factor.

The free substitution parameter is essential. For one ancestral residue against
any positive number of descendant residues, a second theorem gives an exact
conditional likelihood score. At the historical ratio it is nonzero whenever
the total substitution contrast is nonzero. Its sign is determined by the strict
inequality `log(u) + 2(1-u)/(1+u) < 0`, for `0<u<1`. Pooled empirical composition
preserves this obstruction.

A rational binary example has a finite indel-time likelihood exceeding the
infinite-indel-time endpoint by `56311/13505625` after division by the residue
frequency product.

## Scope

The original question is **not closed**. The main result is a necessary interior
condition, not a proof of global optimality. Positive TKF92 fragment continuation,
composition fitting, asymptotic bias and complete boundary classification remain
open here. In the short-row empirical-composition family, fitting an unbounded
substitution distance also drives the likelihood to substitution saturation;
the conditional obstruction is not presented as a finite interior counterexample
to the complete source procedure.

## Deliverables

- `docs/paper.pdf` and `docs/paper.tex`: self-contained mathematical draft and claim map.
- `lean/IndelProfile/`: concrete recurrence, exact scaling, physical feasibility,
  local-maximum theorem, lineage sum and analytic conditional score.
- `lean/palomar/IndelProfile/`: independent Challenge, proof-replay Solution,
  Comparator configuration and v0.4 metadata.
- `checks/verify.py`: independent positive ancestor-family enumeration, exact
  recurrence/scaling comparisons and symbolic identities.
- `checks/profile.py`: physical-coordinate and scale-correction prototype.
- `SOURCES.md`, `CHECKPOINT.md`, `VERIFICATION.md`: novelty audit, rejected routes,
  source fidelity and honest verification boundaries.
- `submission.zip`, manifest and checksum: deterministic Palomar handoff.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Reproduce

```sh
python checks/verify.py
python checks/profile.py --total-length 12 --rho 0.7 --b 0.2 --e 0.6
python lean/scripts/sync_palomar.py --check
python checks/package.py --check
```

`verify.py` uses Python and SymPy. The proof library and Solution have no admissions
or custom axioms. The Challenge intentionally contains theorem placeholders.
Lean compilation, kernel checking, an executed axiom audit, Comparator, NanoDa,
external Palomar submission and human peer review have **not** been performed.

## Credits and license

The-Anh Vu-Le directed the task. OpenAI Codex developed the argument, wrote the
proof drafts and executable checks, and prepared this package. Independent
agent review is recorded in the verification notes. Apache-2.0.
