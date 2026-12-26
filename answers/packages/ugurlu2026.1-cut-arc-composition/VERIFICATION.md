# Verification

The executable checks compare the cut-arc decisions with direct edge deletion. They compare
the reduced containment decisions with independent global parent-choice enumeration and replay
positive witnesses by tracing their root paths. The checks reconstruct the local trees and
recompute their cluster sets.

The pinned Lean build and transitive axiom audit verify the cut-arc and skeleton results.
The standalone archive contains the executable checks, Lean sources, Comparator configuration,
and formalization metadata.
