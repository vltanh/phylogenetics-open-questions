# Palomar submission package

**Research result: Partial for `spin.3`. Lean status: reviewed draft, uncompiled.**

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/` contains the paper, `lean/` contains the substantive development and independent Palomar files, and `checks/` contains executable verification. The deterministic archive `submission/spin.3-sbd-mixture-span.zip` includes the entire source package and an internal SHA-256 manifest; the archive excludes itself and generated TeX auxiliaries.

## Ready-to-upload files

- `lean/palomar/SBDSpan/Challenge.lean`: Mathlib-only independent definitions and 20 theorem holes.
- `lean/palomar/SBDSpan/Solution.lean`: corresponding theorem signatures and canonical proof references.
- `lean/palomar/SBDSpan/comparator.json`: target modules, declarations, standard allowed axioms, NanoDa enabled.
- `lean/palomar/SBDSpan/formalization.yaml`: official v0.4 schema-valid metadata; proof status is explicitly source-reviewed/uncompiled.
- `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`: pinned Lean/Mathlib `v4.37.0-rc1` project.
- `lean/scripts/Audit.lean`: future axiom report.

The source package has been prepared; no external Palomar submission has been made and no service acceptance is asserted.

## Reviewer replay (not executed here)

In an environment with the pinned Lean toolchain and dependencies:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the Palomar Comparator using `palomar/SBDSpan/comparator.json` according to the service's installed interface. This draft does not invent a service-specific CLI command. Inspect all elaboration diagnostics, compare the Challenge and Solution environments, and run NanoDa before describing these proofs as kernel verified.

The intended permitted axiom set is `propext`, `Quot.sound`, `Classical.choice`. Actual kernel dependency extraction has not been run. There are no source-declared axioms. Challenge holes are deliberate and excluded from the development's source-admission count.

## Packaging checks actually run

```sh
python3 checks/verify_stars.py
python3 checks/verify_identities.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/check_package.py
python3 checks/build_submission.py
python3 checks/build_submission.py --check
```

The paper's six numbered results map to 20 explicit comparator targets; the README records their exact names. Definitions and target signatures are generated from the canonical declarations with an independent-source copy and verified by byte comparison. This check establishes source consistency, not successful elaboration.

## Completion criteria still open

Expert review of mathematical novelty; Lean elaboration and kernel replay; Comparator/NanoDa results; external submission. The wider scientific question additionally retains ATR, covarion, statistical calibration and SPIn production integration. None is represented as completed in this package.
