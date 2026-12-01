# Sparse WITCH-NG consensus with exact dense traceback ties

**Partial — a claimed exact consensus acceleration, pending pipeline validation.**

Question [`witch-ng.1`](../../questions.tsv) asks for a faster implementation of
WITCH-NG's consensus dynamic program. This package replaces its compressed dense
grid with sparse weighted chaining while preserving its diagonal/up/left tie
policy over exact rational weights. It includes a practical kernel and an
integration source file for the actual upstream interface.

For `r` supplied cells, `b` supplied column coordinates, and query length `n`, the
dictionary-input algorithm uses `O(r log(r+1) + r log(b+1) + n)` arithmetic
operations and `O(r+b+n)` memory. The current upstream already compresses both
axes; its baseline is a grid of `a*b` active-row/active-column cells. With `k`
HMM alignments, positive support has size at most `k min(n,m)`.

Sparse weighted chaining is established prior work. The contribution is the
audited WITCH-NG application, including its nongap-count scoring factors,
boundary-sensitive exact ties, and a proposed replacement module. We make no
claim to have invented sparse dynamic programming or a generic prefix tree.

## What is included

- [Paper source](docs/paper.tex) and [paper PDF](docs/paper.pdf).
- [Exact-rational Python kernel](implementation/sparse_consensus.py), a JSON
  example, endpoint certificates, and a single-query insertion renderer.
- [Upstream Rust replacement](implementation/matching.rs) and
  [integration instructions](implementation/INTEGRATION.md). Rust is uncompiled.
- Lean proof drafts, pinned dependencies, independent Challenge/Solution files,
  a Comparator configuration, v0.4 metadata, and [submission instructions](SUBMISSION.md).
- [Source and novelty audit](SOURCE_AUDIT.md), [research ledger](RESEARCH.md),
  [paper-to-Lean map](THEOREM_MAP.md), and reproducible checks.

## Main mathematical claims

Each supported cell receives an endpoint Bellman label; these labels attain the
same optimum as the dense recurrence. Exact ties require more than picking an
arbitrary optimum endpoint. At a prefix rectangle, an optimum on its boundary
column wins, taking the greatest row on that column. If no such optimum exists,
the least optimum row wins, then the greatest column on that row. A prefix tree
and an exact-column table implement this rule. Repeating it preserves the whole
matched-pair list.

The Lean draft models finite rational weighted points, strict increasing chains,
the actual dense numeric recurrence, the first-endpoint scan, and repeated
traceback. It proves attainment, optimality, numeric guard bridges, selector
equivalence, traceback existence, uniqueness, and optimality. Every numbered
paper result has a corresponding statement. Array-level Fenwick invariants,
cost bounds, and Python/Rust refinement are paper/source arguments, not Lean
machine-code theorems.

## Reproduce

```bash
python checks/verify.py
python checks/independent_selector_check.py
python checks/audit_package.py
python implementation/sparse_consensus.py implementation/example.json --certificate
```

Recorded exact checks: 20,496 exhaustive matrices, 1,500 random rational
matrices, and 300 HMM-ensemble instances. The exhaustive cases also compare
against brute-force optimum chains. The independent first-endpoint audit covers
324,486 prefix rectangles. An additional 1,000 finite binary64 replays match the
dense oracle; this does not establish general floating-point equivalence.

## Verification boundary

**Lean is an uncompiled, source-reviewed proof draft.** No kernel, Comparator,
NanoDa, or Palomar acceptance is claimed. Proof libraries and the Solution have
no intentional admissions or custom axioms; the independent Challenge contains
its intended holes. No external submission has been made.

The Python kernel is exercised independently. The Rust integration is reviewed
as source but not compiled. The mathematical guarantee is for fixed aggregated
weights with exact arithmetic. No complete WITCH-NG pipeline speedup or new
biological accuracy result has been measured. The original broader engineering
question therefore remains Partial.

## Submission archive

[palomar-submission.zip](palomar-submission.zip) is the complete prepared source
package, with [source hashes](MANIFEST.sha256) and an
[archive hash](PALOMAR.sha256). [REVIEW.md](REVIEW.md) records coordinating and
independent reviews; [SELECTION.md](SELECTION.md) records the batch-wide
previous-work audit. No external submission was made.
