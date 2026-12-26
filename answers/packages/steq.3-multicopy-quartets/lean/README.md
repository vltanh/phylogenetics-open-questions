# Lean verification

The Solution proves the distinct species and arm mass identities, weighted division by two given the branchpoint incidence, and the half-edge sum. The manuscript proves the graph incidence and the statistical and algorithmic claims.

```bash
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MultiCopyMetric/comparator.json
```
