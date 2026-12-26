# Palomar review package

**Question:** `shimodaira2002.1`  
**Result status:** Partial  
**Formal status:** Source-reviewed Lean draft; not elaborated or kernel-checked.

The project follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout. It is prepared for the verification/submission workflow; nothing has been submitted to an external registry.

| Item | Path |
| --- | --- |
| Manuscript | `docs/paper.pdf` |
| Lean project | `lean/` |
| Independent Challenge | `lean/palomar/ScaleDesign/Challenge.lean` |
| Solution | `lean/palomar/ScaleDesign/Solution.lean` |
| Comparator configuration | `lean/palomar/ScaleDesign/comparator.json` |
| Registry metadata | `lean/palomar/ScaleDesign/formalization.yaml` |
| Target list and paper map | `lean/scripts/targets.json` |
| Source/schema receipt | `checks/source-review.json` |
| Computational receipt | `checks/verification.json` |
| Reproducible archive | `submission.tar.gz` |
| Archive manifest and checksum | `checks/submission-manifest.json`, `checks/submission.sha256` |

Lean and Mathlib are pinned to `v4.37.0-rc1`; the copied lockfile pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and transitive dependencies.

## Exact formal scope

Sixteen independent targets use copied definitions for real symmetric 2-by-2 information matrices and nonnegative finite allocations. They include unconditional existence of an optimal two-scale augmentation: compactness, the concrete objective derivative, the one-sided necessary certificate and the affine-line compression are part of the supplied proof. The manuscript's numbered finite-model results map to the targets. No minimizer-existence theorem or KKT condition is introduced as a custom axiom.

The Bernoulli/normal-CDF Fisher and delta-method interpretation is published statistical background outside the finite-information targets. The Python algorithm, its algebraic library and numerical AU adapter are not refined in Lean. Its normal-CDF coefficient rounding has no interval certificate. General c-optimal design and protected-run methods are credited prior art.

## Checks already performed

```sh
python checks/verify.py
python checks/static_audit.py
python checks/build_submission.py
```

The static audit validates the official v0.4 metadata schema, byte-compares definitions and target headers, scans the proof library and Solution for admissions/custom axioms, and checks that Challenge imports only Mathlib. The archive builder verifies every included file against its SHA-256 manifest. These checks do not elaborate Lean.

## Verification still required

From `lean/`, in an environment with the pinned toolchain and Comparator prerequisites:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_targets.py --check
lake env lake comparator --config=palomar/ScaleDesign/comparator.json
```

The Comparator is configured for Lean's standard axioms only (`propext`, `Quot.sound`, `Classical.choice`) and NanoDa. The actual transitive axiom set is not claimed to have been checked. Challenge contains intentional theorem holes; library and Solution source contain none. Elaboration errors may remain because compilation was intentionally omitted.

To reproduce the PDF, run `latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex` in `docs/`. To regenerate the package after an edit, run the three source/check/archive commands above. Keep the question status Partial even if the finite model is subsequently kernel-verified: the original statistical scale-validity question remains broader.
