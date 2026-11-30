# Boundary compression of optimal deletion-only reconstructions

**Question:** `moutet2025.1`. **Result status: Claimed.**
**Formalization status: Partial; source-reviewed, uncompiled Lean drafts.**

This completes the boundary-based graph optimization proposed in Section 6 of
[Moutet, Rivals and Pardi (2025)](https://doi.org/10.1371/journal.pcbi.1012585).
The original paper anticipated the optimization; its optimality, endpoint, and
graph theorems are credited dependencies.

Replace each maximal run of identical observed presence/absence columns by one
column. If `b` is the number of distinct changes between consecutive **whole
columns**, the compressed width `q` is at most `b+1`. Positive block widths are
stored separately. Inflation then gives an exact bijection between the **complete
sets of optimal ancestral alignments**, preserving the actual deletion-event
cost. Every original optimum is constant within each compressed block.

Running the published gap and graph rules at this smaller width gives all optimal
**marginal node-row graphs** in **O(n(b+1)) word-RAM time and space**, from sorted
gap-form input. This is O(nb) for b > 0 and includes b = 0 correctly. Here n is
the number of leaves. An initial raw n by m matrix needs O(nm) preprocessing;
explicitly expanding output rows also costs their expanded size. Graphs at
different vertices describe marginal supports, so their paths cannot be chosen
independently to obtain a jointly valid reconstruction.

## Deliverables and use

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact compressed solver](checks/compressed.py), including distinct-row counts,
  weighted minimum/maximum length, block-presence frequencies under a uniform
  distribution on distinct node rows, and exact row unranking/sampling.
- [Lean library](lean/BoundaryCompression/) and
  [independent Challenge/Solution](lean/palomar/BoundaryCompression/).
- [Coverage map](COVERAGE.md), [source/research log](docs/research-log.md),
  [verification record](docs/verification.md), and [selection audit](docs/selection-audit.md).
- [Palomar package instructions](SUBMISSION.md), reproducible `submission.zip`,
  manifest, and checksum.

```sh
python3 checks/compressed.py
python3 checks/verify.py
python3 checks/independent_review.py
python3 lean/scripts/sync_targets.py --check
python3 checks/build_submission.py --check
```

The solver uses standard-library Python only. A tree is a nested pair with
integer leaves `0,...,n-1`; each leaf row is a sorted list of maximal inclusive
gap intervals, indexed from 1 through `m`. All-gap columns are rejected, as
required by the source model. The core never expands long blocks and uses an
iterative tree traversal.

```python
from checks.compressed import solve

m = 10**100
result = solve((0, (1, 2)), m,
               [[], [(2, m-1)], [(2, m-2)]])
assert result.blocks.q == 4
# Node 3 is the nonroot ancestor of leaves 1 and 2.
summary = result.path_summary(3)
assert (summary["number_of_rows"], summary["min_length"], summary["max_length"]) == (2, 3, m)
```

The optional graph queries use ordinary DAG path dynamic programming. Their
uniform distribution is over distinct possible rows at one node. It is not a
substitution/indel model posterior or the marginal of uniform complete histories.
Counting uses big integers, so linear arithmetic-operation counts do not assert
linear bit complexity for those optional queries.

## Verification

The main exact oracle scored **25,892 feasible raw extensions** across
**11,187 inputs**, and compared **16,986 optimum extensions** and **80,122 node
rows**. It checks literal parent-filtered deletion costs, complete optimum-set
bijections, graph supports, weighted lengths, counts, and unranking. It also
exercises 101-digit coordinates and a 2,000-leaf comb. The second independent
oracle passed **1,097 cases**, scoring **7,622 feasible extensions** and comparing
**1,578 optima**.

There are **16 synchronized Challenge/Solution targets**. The library proves the
new algebraic and local-rule arguments, with the published optimality and graph
characterizations supplied as explicit hypotheses. The full original DPP
correctness theorem, Python refinement, planarity/runtime analysis, and optional
path-query proofs are not newly formalized. These limits are the same in the
paper, coverage map, and metadata.

No Lean compilation, kernel verification, executed axiom audit, Comparator,
NanoDa, human peer review, or Palomar submission has occurred. No implementation
or Solution proof contains `sorry`, `admit`, an added axiom, or native-evaluation
proof; the standalone Challenge has intentional placeholders.

The result concerns rooted binary trees and unit-cost deletion-only parsimony.
It does not settle the separate affine-cost or general insertion/deletion
questions. Prior work on `maddison1995.1`, `zhang2010.1`, and `moutet2025.2` was
excluded during selection; the detailed audit is included.
