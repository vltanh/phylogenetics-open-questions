# DistanceBlobTests

The Lean library and Solution formalize the max-norm distance to the positive-gap cut ray, its bound at a null point, the strict inversion of the deterministic log-det error bound, and the outgroup sum ordering.

```bash
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/DistanceBlobTests/comparator.json
```

The Challenge supplies the interfaces. The Solution and the transitive axiom audit use the pinned Lean and Mathlib revisions.
