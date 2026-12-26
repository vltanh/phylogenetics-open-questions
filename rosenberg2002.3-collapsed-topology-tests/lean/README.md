# Lean and Palomar preparation

Source-reviewed uncompiled drafts, Lean4/Mathlib v4.37.0-rc1. Dependency revisions are pinned in `lake-manifest.json`.

```bash
python scripts/sync_targets.py --check
# Optional future kernel validation, not performed in this task:
lake update
lake build
lake env lean scripts/Audit.lean
```

The independent challenge is `palomar/CollapsedTopology/Challenge.lean`; only that file intentionally contains target holes. The solution wrappers import the complete library. Comparator configuration permits only the standard `propext`, `Quot.sound`, and `Classical.choice` set; this is a configuration, not a completed runtime axiom audit. Read the root `VERIFICATION.md` and paper Section6 for exact proof scope.
