# Palomar submission package

## Included inputs

The package follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout:

- `docs/paper.tex` and `docs/paper.pdf`;
- `lean/QuartetErrors/` with shared pure definitions and complete proof-script drafts;
- pinned `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`;
- `lean/palomar/QuartetErrors/Challenge.lean` with 24 deliberately admitted statement targets;
- matching `Solution.lean`, Comparator configuration, and `formalization.yaml`;
- `lean/scripts/Audit.lean` for a future axiom/dependency audit;
- `lean/scripts/package_targets.py` for deterministic target regeneration;
- exact-rational implementation and independent replay checks;
- verification and source-selection records.

## Declared status

**Ready as an uncompiled draft submission package; not kernel-verified.** Mathematical review, source-level correspondence, static package checks, and exact-rational regression checks are complete. Lean elaboration, the kernel audit, Comparator, and NanoDa remain pending. No actual Palomar upload is asserted. Overall question status is **Partial**; the local mathematical results are **Claimed**. The metadata uses `source-reviewed-uncompiled` alignment status and explicitly records these pending steps.

`enable_nanoda: true` requests NanoDa in a future Comparator run. It is not a successful-run claim. The Challenge placeholders are intentional and are excluded from the proof-development placeholder count; there are no placeholders in the proof library or Solution.

## Reproduce and submit

From the question directory:

```sh
python checks/verify.py
python checks/verify_preservers.py
python checks/static_package.py
```

If proof statement signatures are intentionally changed:

```sh
python lean/scripts/package_targets.py
python checks/static_package.py
```

Re-review the paper after any statement change. From `lean/`, a future compilation-enabled reviewer can run `lake build` and `lake env lean scripts/Audit.lean`, then run the Comparator with the supplied configuration. Submit the entire question directory, preserving relative paths. The shared `Defs.lean` module is the sole import of the Challenge and contains no theorem proof dependency.

The original scientific question remains partially open. This package should be described as exact local conditional-error regions, a complete preserver classification with sharp safety cutoffs, and a constructive ambiguity result, not a complete solution of gene-tree estimation error.

## Archive and local audit

The ready-to-upload file is `submission.zip`; it preserves every relative path above. `manifest.json` records SHA-256 for each included source and `submission.sha256` records the archive checksum. Run `python checks/static_review.py` for package consistency, then `python checks/package.py` to regenerate after an edit. The static checker needs Python 3.11+, PyYAML and jsonschema; exact arithmetic checks use the standard library.
