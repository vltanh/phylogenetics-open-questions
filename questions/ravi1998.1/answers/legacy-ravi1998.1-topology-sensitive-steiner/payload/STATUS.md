# Status: Partial

**Question:** `ravi1998.1`, Alignment optimization, Ravi–Kececioglu (1998), Section 4, p. 365.

**Result:** topology-dependent weighted guarantees for the original small-leaf-subset median candidate algorithm, with degree-range, finite-depth, and original-edge consequences.

**Package date:** 2026-11-29 (America/Chicago).

**Recommended PR label:** `Partial`.

## Established in the mathematical draft

1. Actual candidate labelings satisfy the explicit topology-weighted reference-cost bound whenever every rooted child count is at most the subset budget.
2. The proof works for any fixed choice among tied exact medians and for repeated sequence labels attached to distinct occurrences.
3. Nonregular internal child counts in `[d,p]` give `(d+1)/(d−1)`; the root need not meet the lower bound.
4. Mixed-degree paths obey an exact finite-depth envelope, with equality for constant-degree coefficient paths.
5. An auxiliary edge root can be removed, giving an actual labeling and ratio statement on the original tree.
6. Exact rational certificates can be optimized over eligible edge and vertex roots, and combined with the credited published finite-leaf bound.

## Verification completed

| Check | Outcome |
| --- | --- |
| Independent mathematical and primary-source review | No flaw found under the stated assumptions; see `INDEPENDENT_REVIEW.md` |
| Source review of Lean definitions and proof structure | Completed by authoring and independent agents; selected Mathlib APIs inspected |
| Literal candidate semantics | Disjoint occurrence identifiers, true subsets, fixed tie selection, original two-point convention documented |
| Exact finite experiments and independent candidate optimization | PASS; full counts and seed in `checks/results.json` |
| Standalone Challenge/Solution source synchronization | Twelve exact target signatures and verbatim definitions |
| Intentional proof admissions | Zero in canonical proofs and Solution; twelve placeholders in Challenge |

## Verification not performed

Lean compilation/elaboration, kernel replay, Comparator, NanoDa, and the prepared axiom-audit command have **not** been run. Source review does not certify that every tactic elaborates. The dependency versions are pinned for downstream checks. Standard permitted axioms are configured, but no executed audit of theorem dependencies is claimed.

## What remains open

- The exact worst-case ratio on an arbitrary prescribed topology.
- A useful new guarantee when the median budget is below a required child count.
- Stronger nonuniform sampling or joint-root analyses that improve these certificates.
- The separate arbitrary-tree size-three question, `ravi1998.2`.
- Formal refinement of the Python certificate implementation, sequence-median computation, and the externally credited literature baselines.

No new hardness theorem, general PTAS, or sharp characterization is claimed. Publication priority is not certified. Palomar submission and acceptance have not occurred.
