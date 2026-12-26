# Exact mutation-collapse risk and optimal site allocation

**Question:** `helmkamp2012.3` — mathematically analyze mutation effects on the distance summaries studied by Helmkamp, Jewett and Rosenberg (2012).

**Status: Partial.** The result concerns the probability that a minimum pairwise distance becomes zero because an input locus has no mismatches. The broad question about all summary methods and species-tree accuracy remains open.

## Result

For a locus with `k` sites, the explicit conditional match channel is

`p(U) = b + c U^lambda`, with `U` uniform on `[0,1]`.

Parameters satisfy `b >= 0`, `c > 0`, `b+c <= 1`, `lambda > 0`. The constant-size MSC–JC pair model has `b=1/4` and `c=3 exp(-lambda*tau)/4`, where `tau` is the pair's species-divergence time.

The actual integrated probability `q_k = integral_0^1 p(u)^k du` obeys

`q_0=1`, `(1+lambda*k) q_k = (b+c)^k + lambda*k*b*q_(k-1)`.

This evaluates successive probabilities using a constant number of arithmetic operations. Finite bounds preserve both exponential decay and the factor `1/(k+1)`. Independent loci of arbitrary positive lengths have exact zero-collapse risk `1-product_i(1-q_i)`.

For a **fixed number of independent loci**, known prospective parameters, and a **fixed total site budget**, adding each next site to the locus with largest survival ratio `(1-q_(k+1))/(1-q_k)` gives a global optimum. The returned certificate compares every selected gain with every available gain. Identical loci admit balanced optimal allocations.

The optimized objective is one pair's zero-collapse risk. It is not overall topology accuracy, an allele-versus-locus tradeoff, an adaptive design after observing data, or an estimated-parameter guarantee. Qualitative collapse and generic greedy resource allocation are credited prior work.

## Use

```sh
python prototype/design.py \
  --channels '1/4,1/8,1/3;1/4,1/2,2;1/4,2/3,1' \
  --budget 30
```

Each channel is a rational `b,c,lambda` triple. This example returns lengths **6, 8, 16** and exact risk approximately **0.0308051**, versus **0.0563121** for equal lengths. The code uses exact rational arithmetic and emits an optimality certificate. Supplying the attenuation `c` avoids treating a rounded exponential as an exact input.

The allocation loop uses `O(m + (N-m) log m)` rational arithmetic/comparison steps and `O(m)` records. Bit complexity and the Python-to-Lean refinement are not certified.

## Deliverables and checks

- [Manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Scope and verification status](STATUS.md), [paper-to-Lean map](docs/COVERAGE.md), and [prior-work audit](docs/RESEARCH.md).
- A concrete Lean library, independent Mathlib-only Challenge/Solution, 27 targets and 15 shared definitions, pinned dependencies, Comparator and v0.4 metadata.
- Exact solver and independent verification against binomial sums, literal polynomial integrals, full allocation dynamic programming, and finite outcome enumeration.
- A submission archive prepared for Palomar validation; no external submission has been made.

```sh
python checks/verify.py
python lean/scripts/sync.py
```

Exact checks pass: 1,476 recurrence values; 405 literal integrals; 1,476 kernel bounds; 1,386 independent allocation-DP comparisons; 2,898 enumerated competitors; 475 balanced designs; seven complete Boolean laws; 50 rejected nonoptimal certificates.

**Lean is a source-reviewed, uncompiled draft.** No elaboration, kernel check, executed axiom audit, Comparator or NanoDa success is claimed. Proof libraries and Solution have no admitted proofs or custom axioms. Only Challenge contains intentional theorem placeholders.

Future machine-check commands, not run here:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MutationCollapse/comparator.json
```

The Palomar project is `helmkamp2012.3-mutation-collapse-design/lean`. Scientific novelty and independent human review remain outstanding.

## Submission archive and selection record

- [Submission archive](submission.zip), [payload manifest](submission-manifest.json), and [archive checksum](submission.zip.sha256).
- [Selection and priority](docs/SELECTION.md), including repository exclusions and literature answers.
- [Handoff instructions](SUBMISSION.md). Rebuild or verify the archive with `python checks/package_submission.py` or `python checks/package_submission.py --check`.
