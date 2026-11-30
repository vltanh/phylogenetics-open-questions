# Palomar submission bundle

`palomar-submission.zip` contains the manuscript, complete Lean proof draft,
standalone Challenge and Solution, metadata, pinned Lake environment, source
and finite checks, and Apache-2.0 license. Paths match the question directory;
the Lean project root is `lean/` after extraction.

## Entry points

- Paper: `docs/paper.pdf`
- Metadata: `lean/formalization.yaml` (byte-identical to the canonical copy in
  `lean/palomar/FoldingGap/formalization.yaml`)
- Challenge: `lean/palomar/FoldingGap/Challenge.lean`
- Solution: `lean/palomar/FoldingGap/Solution.lean`
- Comparator config: `lean/palomar/FoldingGap/comparator.json`
- Audit entry point: `lean/scripts/Audit.lean`

The Challenge imports only Mathlib and contains an exact copy of the shared
models. Its two theorem placeholders are intentional. The Solution imports the
complete development and contains no proof holes or custom axioms.

## Status to report on submission

**Complete, source-reviewed proof draft; not compiled.** Source/header checks,
independent finite graph checks and official metadata-schema validation passed.
Lean, Comparator, Nanoda and the kernel-axiom audit were not run. Do not describe
this bundle as kernel-verified or as an accepted Palomar submission.

The package is prepared for submission. No external submission has been made.

## Rebuild

From the question directory:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/static_audit.py
python submission/build_bundle.py
```

`SHA256SUMS` records the bundle digest. ZIP entries use fixed timestamps for a
reproducible source bundle. LaTeX auxiliaries, dependencies and build outputs
are excluded. `bundle_manifest.json` lists every packaged file with its digest.
