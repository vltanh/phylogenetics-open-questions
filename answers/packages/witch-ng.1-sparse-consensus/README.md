# Sparse WITCH-NG consensus with exact dense traceback ties

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

SparseTrace uses positive coordinates and a chain score in a rectangle. Equivalence and uniqueness concern the actual dense diagonal, up and left order. This preserves exact weighted consensus scores and the specified traceback. The runtime depends on supported matches and active columns, so dense inputs need not benefit.

**Partial.** The consensus kernel has a sparse implementation. End-to-end performance depends on the rest of the alignment pipeline.

Question [`witch-ng.1`](../../../questions/witch-ng.1.json) asks for a faster implementation of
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
  [integration instructions](implementation/INTEGRATION.md).
- Lean proofs, pinned dependencies, independent Challenge/Solution files,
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

The Lean library models finite rational weighted points, strict increasing chains,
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

The Python checks enumerate small matrices, compare brute-force chains, and exercise generated HMM ensembles. The Rust module includes an independent dense recurrence, exhaustive compressed grids, adversarial rounded sums and an overflow check.

## Verification boundary

The standalone release build uses Rust 1.85.1. For aligned finite binary64 inputs, the [direct comparison](checks/REVIEW.md) exercises the pinned upstream code and the sparse kernel. The benchmark uses synthetic sparse maps. It establishes neither complete pipeline speed nor biological accuracy.

## Submission archive

[Source archive](palomar-submission.zip), [manifest](MANIFEST.sha256), [checksum](PALOMAR.sha256), [verification](REVIEW.md), [question selection](SELECTION.md).
