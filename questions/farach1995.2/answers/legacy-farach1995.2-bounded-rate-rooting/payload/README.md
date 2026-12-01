# Exact bounded-rate dating and rooting

**Catalogue question:** `farach1995.2` — intermediate models between additive and ultrametric trees with bounded variation in evolutionary rates.

**Status:** partial positive result, provisional novelty. The input is a supplied positive weighted tree; noisy distance fitting and unknown-topology search remain open. The paper and Lean draft were source-reviewed. Lean compilation, kernel checking, the executable axiom audit, Comparator and NanoDa were **not run**.

## Result

For contemporaneous leaves and actual branch rates in `[1,R]`, simultaneous node dates exist exactly when **every vertex's longest descendant-leaf distance is at most R times its shortest**. All feasible root ages and a constructive date assignment follow.

On a proposed root edge of length `L`, let `a,b` be the nearest-leaf distances in its two components. An optimum root lies at

`max(0, min(L, (L+b−a)/2))`

from the first endpoint. Farthest distances and the components' internal requirements determine the exact rate range there. A two-pass algorithm computes all directed component summaries, the global optimum, a dated witness and, for a specified `R`, **every feasible root interval**. It handles multifurcations and degree-two vertices. The arithmetic count and storage are linear in vertices plus edges; exact rational bit costs are additional.

A root-to-tip ratio alone is insufficient: the accompanying counterexample gives an arbitrarily bad descendant obstruction behind a long stem. A separate attempted hardness reduction was rejected and documented rather than used.

## Files

- [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex): five-page paper draft, including complete proofs and limits.
- [`checks/rooting.py`](checks/rooting.py): exact-rational algorithm, standard library only.
- [`checks/verify.py`](checks/verify.py), [`checks/verification.json`](checks/verification.json): independent date-interval checks and exact failed-route certificates.
- [`lean/BoundedRate/`](lean/BoundedRate/): actual tree, date, root and traversal proof drafts.
- [`lean/palomar/BoundedRate/`](lean/palomar/BoundedRate/): independent Challenge, Solution, Comparator configuration and v0.4 metadata.
- [`lean/scripts/Audit.lean`](lean/scripts/Audit.lean): enforcing axiom audit, prepared but unexecuted.
- [`lean/scripts/sync_palomar.py`](lean/scripts/sync_palomar.py): definition/signature synchronization and source-hole checks.
- [`COVERAGE.md`](COVERAGE.md): paper-to-Lean correspondence and formalization limits.
- [`RESEARCH.md`](RESEARCH.md): author-intent/source status, novelty search, failed reduction and remaining problem.

## Run the algorithm and completed checks

From this directory:

```sh
python checks/rooting.py checks/example.json --rate 3
python checks/verify.py
python lean/scripts/sync_palomar.py --check
```

The example has optimum `R=3`, one root half a unit from `v` on edge `vu`, and ages `h(root)=5/2`, `h(v)=2`, `h(u)=1`. Input is JSON with an `edges` list `[u,v,length]`; lengths may be rational strings. The tree must be nontrivial, connected and have strictly positive lengths. Its degree-one vertices are the contemporaneous taxa. Output contains the optimum root and exact ages; `--rate` also returns every feasible interval.

Completed deterministic verification covered 90 binary/multifurcating trees, 1,045 edges, 93,367 root-interval checks, 1,135 exact date witnesses and 17,765 checks below predicted edge optima. The oracle propagates age intervals directly on the graph, independently of the summary formula. These finite checks supplement the general proof; they are not a replacement for it.

## Prepared Palomar package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Lean and Mathlib are pinned to `v4.37.0-rc1`; the exact Mathlib revision and transitive pins are in `lean/lake-manifest.json`. The standalone Challenge imports only Mathlib and contains an exact copy of the definitions plus 16 intentional target holes. Solution imports the proof library, does not import Challenge, and restates the same signatures. Library and Solution contain no `sorry`, `admit`, custom axiom or unsafe declaration in the source scan.

Future verification commands, **not executed in this work**, are:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run Palomar's Comparator and NanoDa using `palomar/BoundedRate/comparator.json`. The enforcing audit imports every library module and rejects any dependency outside Lean's standard `propext`, `Quot.sound` and `Classical.choice`. Metadata uses `proved` for supplied source proof bodies, with explicit uncompiled status; it does not report a completed kernel verification. No external submission or source-author endorsement is claimed.

The elementary rational-closure and complexity analyses and the Python implementation are documented and checked, but not formalized as Lean cost or executable-equivalence theorems. Historical priority remains provisional pending specialist review.

## Downloadable submission bundle

[`submission.zip`](submission.zip) contains this complete question directory, including the paper,
proof draft, independent Challenge/Solution, metadata and reproducibility checks. The archive's
project path is `farach1995.2-bounded-rate-rooting/lean`.
[`submission-manifest.json`](submission-manifest.json) records every source-file SHA-256, and
[`submission.sha256`](submission.sha256) records the archive checksum. Rebuild and verify every
archived byte with `python checks/package_submission.py`.

[`REVIEW.md`](REVIEW.md) records the independent review and validation limits. The bundle is
prepared for submission; it has not been submitted to Palomar or externally reviewed.
