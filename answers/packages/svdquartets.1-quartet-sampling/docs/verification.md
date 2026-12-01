# Verification record

Verified on **2026-11-29** in a clean GitHub Actions environment.

- Source commit: `1f3d2b03a49f146fd84b3de9ff14939748ce4377`.
- CI run: `46271851153`; job: `141374298253`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: exact revision recorded in `checks/verified-sources.json` and `lean/lake-manifest.json`.

The full library and both Palomar modules built successfully. All nine declarations in `lean/scripts/Audit.lean` depend only on `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx` or additional axiom occurred. The independent Challenge contains the six intentional theorem placeholders; the Solution and library contain none.

The mechanical synchronization check confirmed that all shared definitions and six submitted theorem types agree. The Comparator accepted the Solution with both **NanoDa** and the **Lean default kernel**.

The independent Python checks passed for all configurations and all quartet queries on 6, 9 and 12 taxa, including validity of the binary hierarchies, uniqueness of each quartet label, distinctness of configurations, exact witness counts, disjointness, and the observation bridge. Eight exact sampling experiments enumerated **70,244** ordered samples, verifying the avoidance moments and lower bound using rational arithmetic.

`checks/verification-output.txt` contains the successful transcript. `checks/verified-sources.json` gives SHA-256 hashes of every checked Lean source, the pinned project configuration and synchronization script. Core proof sources were left unchanged after this successful run. Subsequent edits update documentation, verification records and packaging only.

## Scope

The formal theorems concern `n=3k≥6`, independent uniform sampling with replacement, and exact quartet-label observations. Trees use the explicit binary-cluster-hierarchy definition in both paper and code; the distinctness of the unrooted quartet systems is proved. No separate graph-isomorphism formalization, full site-data lower bound, or complete solution of every interpretation of the catalogue question is asserted.

The finite inequalities are formally verified. The `n³ log n` terminology describes their scaling; no separate asymptotic-limit theorem is needed or submitted. Independent human review and external-author endorsement have not been obtained.
