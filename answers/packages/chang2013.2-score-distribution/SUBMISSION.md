# Palomar submission package

Project path: `drafts/chang2013.2-score-distribution/lean`

- Challenge: `ScoreDistribution.Challenge`
- Solution: `ScoreDistribution.Solution`
- Metadata: `lean/palomar/ScoreDistribution/formalization.yaml`
- Comparator: `lean/palomar/ScoreDistribution/comparator.json`
- Archive: `palomar-submission.zip`

The pinned build and sandboxed Comparator accepted all 14 original targets
with Lean and NanoDa under the shipped configuration. Reproduce the pinned
build and target dependency audit with these commands.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The solution sources contain no proof admissions or extra axioms. The standalone Challenge deliberately has 14 theorem placeholders. Its definitions are copied byte-for-byte from `ScoreDistribution/Defs.lean` and checked by `checks/static_audit.py`. The source declarations and manuscript share the same LCA model, score decomposition, and subset recurrence. The local Comparator run used separate Challenge and Solution exports with
the pinned toolchain’s `bin` directory first on `PATH`. The enforcing audit
checked 286 library and Solution declarations and accepted only the standard
`propext`, `Quot.sound`, and `Classical.choice` dependencies.

To regenerate the immutable source archive after edits:

```sh
python3 lean/scripts/build_palomar.py
python3 checks/static_audit.py
python3 checks/package.py
```

`manifest.sha256` covers the archived source and manuscript files. `submission.sha256` identifies the archive bytes. Temporary TeX files, caches, render images, and the archive itself are excluded from its content manifest. No Palomar registration has been performed.

The metadata audit uses the bundled `checks/formalization-v0.4.schema.json`, copied from the [official v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json) on 2026-11-29. It needs Python `PyYAML` and `jsonschema`; if either is unavailable, the audit explicitly records that metadata validation was skipped. No host-specific path or network request is needed.
