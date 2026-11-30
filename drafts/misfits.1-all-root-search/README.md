# Exact root search for MISFITS

**Question:** `misfits.1` — Nguyen, Klaere and von Haeseler (2011), Discussion p. 150: search for the tree root minimizing extra substitutions.

This package gives an exact implementation of that finite optimization problem for a fixed binary unrooted tree and fixed source/destination pattern counts. Every edge, including pendant edges, is considered. Each root receives its own optimal transportation matching, with an exact integer primal/dual certificate.

- [Manuscript](docs/paper.pdf) · [LaTeX](docs/paper.tex)
- [Lean proof modules](lean/AllRootMisfits/Main.lean) · [Independent Palomar challenge](lean/palomar/AllRootMisfits/Challenge.lean)
- [Reference implementation](checks/all_roots.py) · [Example](examples/common-root-obstruction.json)
- [Source and novelty review](SOURCES.md) · [Verification record](VERIFICATION.md) · [Submission instructions](SUBMISSION.md)

## Results

1. Cached Fitch messages compute all `2n−3` root-edge costs for each transformed character using exactly `5n−8` summary merges. The implementation uses linear traversals with fixed-alphabet bit masks.
2. The best root for one pattern pair has cost `m + 1[the patterns differ at every taxon]`, where `m` is its unrooted parsimony score.
3. The joint root optimum lies between the transportation optimum of those individual-root costs and that value plus the real transported mass. Any two root optima differ by at most that mass; this bound is sharp.
4. The lower bound is attained exactly when one root supports every positive entry of some optimum lower-bound flow. A quartet gives joint optimum **3** although independently rooting its two pairs gives **2**.
5. Every reported root cost and the global choice are independently certified by integer transportation feasibility, dual inequalities, and equal primal/dual values. Destination-capacity matching is supported through a zero-cost slack row.

The fixed-root OSM interpretation, Fitch algorithm, rerooting principle, and transportation primitives are established background and are credited. The draft supplies their concrete all-root combination and accompanying characterizations. Targeted searches did not locate a matching implementation; publication priority is not certified.

## Run

Python 3.10+ and the standard library suffice:

```bash
python checks/all_roots.py examples/common-root-obstruction.json
python checks/verify.py
python checks/independent_assignments.py
python lean/scripts/sync_package.py --check
```

The example's edge decomposition `[[0,1],[2,3]]` represents the quartet `01|23`. Root IDs are assigned by the specified preorder: `e0` is the distinguished edge; the remaining edges within the first component follow, then those within the second component, including pendant edges. Its root values are `[4,3,3,4,4]`; `e1` and `e2` are both optimal. Root IDs depend on the supplied decomposition, but the physical optimum and all edge scores do not.

Input patterns use `A,C,G,T`; `mass` is a nonnegative integer. `target_mode: "exact"` requires balanced totals. `target_mode: "capacity"` allows unused destination slots; output identifies the added slack row and the augmented margins. Every returned flow uses those explicitly reported margins. The solver uses capacity-aware residual augmentations, not individual-copy expansion. Its worst-case phase bound is the augmented integer mass; no strongly polynomial implementation bound is claimed.

## Formal status and scope

**Source-reviewed, uncompiled research draft.** Twenty-two synchronized targets cover the paper's numbered finite claims. Library and Solution files contain no proof holes or added axioms. Independent agents reviewed the source and mathematical correspondence. No Lean compilation, kernel replay, executed dependency audit, Comparator, NanoDa, external submission, or human expert review is claimed.

The Lean development proves optimality against actual ancestral assignments, correctness of the concrete cached recursion, exact root enumeration and merge count, root-minimum formulas, transportation certificate soundness, selection correctness, bounds, equality characterization, and witnesses. The operation-count theorem counts summary merges. It does not formalize Python execution, machine arithmetic costs, or the min-cost-flow solver's internal implementation. Published OSM semantics are identified background rather than assumed Lean axioms.

Pattern likelihood fitting, biological root identification, and calibration of a bootstrap test after minimizing over roots are separate questions. The supplied counts and tree are the inputs to the solved optimization task.
