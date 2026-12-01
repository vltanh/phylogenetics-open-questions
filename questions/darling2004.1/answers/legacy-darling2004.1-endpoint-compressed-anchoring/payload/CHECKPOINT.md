# Attempt record and remaining work

## Completed route

Endpoint dominance reduces arbitrary-weight, arbitrary-threshold noncollinear anchoring to one best chain per pair of endpoints. This avoids enumerating all internal chains and gives the exact quadratic formulation, recurrence, solver, and formal proof draft in this package.

## Parked route

The initial idea was a fixed-parameter search in the number or total weight of deleted anchors. A deficient common strip must be deleted or connected to another retained strip by deleting intervening anchors. This suggested a bounded branching rule after proving atomicity of initial common strips.

The route was stopped before claiming a theorem. Threshold-two MSR already has extensive FPT results, so a new FPT label alone would duplicate known work. Arbitrary-threshold weighted atomicity and a clean parameter-bound proof were not completed. No such theorem, runtime claim, or Lean target is included. Endpoint compression gave a clearer direct result for the original weighted threshold objective.

## Still open or unverified

- A faster exact packing algorithm or useful parameterization of the compressed graph.
- Measured scalability on realistic Mauve anchor sets and a reliable solver-selection rule.
- Subset anchors, unresolved duplicated occurrences, and overlaps before preprocessing.
- An independent human novelty and mathematical audit.
- Lean compilation, kernel/dependency audit, Comparator, NanoDa, and actual Palomar submission.

The broader batch also parked Paten's MSLC complexity problem after recording its missing reduction argument; that separate question is described in `RESEARCH_SELECTION.md`, not claimed solved here.
