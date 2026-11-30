# stefankovic2007-pitfalls.4 — TN93/HKY mixture topology is identifiable

**Status: Claimed**, as a literature-derived resolution in the original fixed-composition model. The Lean proof is a reviewed draft, **not compiled or kernel checked**. No new linear invariant or historical-priority claim is made.

For every positive stationary composition shared across components, arbitrary finite mixtures on one quartet topology under positive finite-time Tamura–Nei or HKY evolution have an explicit signature: one of three linear scores is strictly positive, and the other two are zero. Two different topologies therefore cannot generate the same distribution. The number of mixture components is unrestricted. The shared composition can be recovered from a leaf marginal.

## Why this addresses the original question

The detailed 2007 framework fixes one stationary distribution π for its entire transition-matrix set M, then chooses all component edge matrices from M. Shared π is therefore part of the original model. Edge rates and lengths can vary within and between components.

Casanellas, Homs and Torres (2024), Proposition 5.11 and equation (5.4), already provide the relevant TN93 linear topology invariants. Their explicit formula, restricted to positive continuous-time parameters, yields the strict sign used here. This package makes the resulting mixture resolution explicit, supplies an elementary proof and an estimator, and records a formalization draft. See [literature.md](docs/literature.md) for precise source locations and the prior-work audit.

## The separating statistics

In state order A,G,C,T, define

    u = (1/πA, −1/πG, 0, 0)
    v = (0, 0, 1/πC, −1/πT).

For each candidate pair containing taxon 1, compute the expectation of u on those two leaves and v on the other two. On topology 12|34,

    F12 = r1 r2 y3 y4 (1−h0) (1/πA+1/πG) (1/πC+1/πT) > 0,
    F13 = F14 = 0.

The r and y factors are the positive pendant contrast eigenvalues; h0 is the internal between-block eigenvalue. The proof derives these identities from the actual 256-pattern Markov distribution. Linearity then extends them to all finite mixtures. A standard quartet-determination theorem gives the larger-tree implication; that existing graph theorem is cited separately from the new formal targets.

## Practical quartet estimator

The included program counts alignment patterns, estimates the common composition using pooled frequencies with half-count smoothing, evaluates all three scores, and reports their maximizers. Optional supplied frequencies avoid composition estimation. Arithmetic after counting is exact rational arithmetic.

```sh
python3 checks/infer_quartet.py --fasta four_taxa.fasta
python3 checks/infer_quartet.py --counts checks/example_counts.json
python3 checks/infer_quartet.py --counts checks/example_counts.json --pi 1/10,2/10,3/10,4/10
```

The FASTA input must contain four equal-length sequences; sites with ambiguity or gaps are skipped and counted in the report. Taxon indices follow input order. The count format maps four-letter patterns to nonnegative integers, for example `{"AAGG": 12, "AGCT": 3}`. The score gap is **not** a confidence level. No claim of uniform sample efficiency is made; arbitrarily weak phylogenetic signal is allowed.

## Contents and executed checks

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- Lean project in `lean/`, with independent Challenge, Solution, Comparator configuration and formalization metadata.
- [Verification record](docs/verification.md), [independent review](docs/independent-review.md), and [selection audit](docs/selection-audit.json).
- Exact rational direct-law checks and a reproducible certificate in `checks/`.
- [Submission handoff](SUBMISSION.md), [complete archive](submission.zip), `MANIFEST.sha256`, and `submission.sha256`.

Run from this directory:

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 checks/package_submission.py
```

The arithmetic audit checks ten genuine TN93 stochastic kernels, six direct quartet laws, every leaf marginal, three finite mixtures, the unknown-composition estimator, and exact star-boundary degeneracy. Source review and metadata checks are separate from Lean elaboration. Only the independent Challenge contains intentional proof holes.

## Scope

This answers same-topology mixture **topology identification** for the original common-composition model, including all positive finite-time TN93/HKY parameters. It does not identify mixture components, weights or branch lengths; assert homogeneous maximum-likelihood consistency; cover component-specific stationary distributions; or distinguish collapsed internal branches. At a star boundary all three scores vanish, as they must.

Dependency pins and the Palomar layout follow `fischer2025-perfect.3-fixing-taxon-extremum`. No Lean compilation, kernel audit, Comparator run or external submission was performed. This is an AI-assisted research and formalization draft; no human endorsement or peer review is represented.
