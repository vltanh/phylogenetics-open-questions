# Palomar review and submission package

This package is ready for the subsequent formal-checking and submission stage. **It has not been compiled, kernel checked, externally submitted or accepted.** The requested workflow excluded Lean compilation.

## Entry points

- Challenge: `lean/palomar/GeneWeights/Challenge.lean`
- Independent solution: `lean/palomar/GeneWeights/Solution.lean`
- Comparator: `lean/palomar/GeneWeights/comparator.json`
- Metadata and official schema: `lean/palomar/GeneWeights/formalization.yaml`, `v0.4.schema.json`
- Exact pins: `lean/lean-toolchain`, `lean/lake-manifest.json`
- Future axiom audit: `lean/scripts/Audit.lean`
- Manuscript: `docs/paper.pdf`, `docs/paper.tex`
- Source and exact numerical checks: `checks/`
- Complete archive: `palomar-submission.zip`

Challenge and Solution import only Mathlib and share the exact model definitions. The Challenge has 19 intentional proof placeholders. Every target and helper has a full Solution proof draft; the audit rejects solution admissions, custom axioms, stale snapshots and extra independent imports. Metadata validates against the bundled official v0.4 schema.

The comparator permits only `propext`, `Quot.sound` and `Classical.choice`. This is an allowed ceiling, **not** an observed transitive axiom set: no `#print axioms` command has run. Model assumptions are explicit MSC and symmetric error-channel probabilities; the likelihood, observation bridge and portability conclusion are proved rather than assumed.

## Reproduce the source package

From this directory, with Python 3, PyYAML and jsonschema:

```bash
PYTHONDONTWRITEBYTECODE=1 python checks/verify.py
PYTHONDONTWRITEBYTECODE=1 python lean/scripts/package.py
PYTHONDONTWRITEBYTECODE=1 python lean/scripts/package.py --check --zip
```

The ZIP uses fixed timestamps and a sorted member list. Its verification checks exact member names, byte-for-byte equality with the source files, every manifest SHA256 and ZIP CRCs. The archive hash and archive-verification report are excluded from recursive manifests. Render logs and transient files are not packaged.

## Next formal stage

1. Resolve the pinned Lean and Mathlib toolchain and build the modular and independent Solution files.
2. Address any elaboration defects, then regenerate snapshots and rerun the source audit.
3. Run `lean/scripts/Audit.lean`, inspect actual transitive axioms, and execute the supplied comparator/Nanoda configuration.
4. Recheck the paper-to-proof map if statements change.
5. Resolve maintainer authorship, specialist novelty assessment and venue requirements before external submission.

No Palomar account action, upload or author contact was performed.
