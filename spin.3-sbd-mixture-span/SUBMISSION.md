# Palomar submission package

**Research label: Partial for `spin.3`. Formal status: source-reviewed, uncompiled Lean draft.**

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. One question directory contains the joint paper, canonical SBD/ATR development, independent Challenge/Solution suites, exact checks and a deterministic archive. The directory/archive name is retained from the original SBD PR while its contents now include the ATR extension.

## Ready-to-upload suites

| Suite | Independent Challenge | Matching Solution | Targets |
|---|---|---|---:|
| SBD | `lean/palomar/SBDSpan/Challenge.lean` | `lean/palomar/SBDSpan/Solution.lean` | 25 |
| ATR | `lean/palomar/ATRSpan/Challenge.lean` | `lean/palomar/ATRSpan/Solution.lean` | 18 |

Each suite has `comparator.json` with NanoDa enabled and `formalization.yaml` validated against the archived official v0.4 schema. The Challenges import only Mathlib and duplicate actual model definitions and target signatures from canonical source. Elementary structure/instance obligations are included where required; no substantive theorem is imported into a Challenge. The Solutions reuse the corresponding canonical proofs without importing the Challenges.

`lean/lakefile.toml`, `lean/lake-manifest.json` and `lean/lean-toolchain` pin Lean/Mathlib `v4.37.0-rc1`; the manifest fixes Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. `lean/scripts/Audit.lean` requests future axiom reports for all 43 targets.

The archive `submission/spin.3-sbd-mixture-span.zip` contains the complete package plus a source SHA-256 manifest. It excludes itself, generated TeX auxiliaries and cache files. `submission/ARCHIVE.sha256` gives its digest.

## Reviewer replay: not executed here

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the installed Palomar Comparator interface once with `palomar/SBDSpan/comparator.json` and once with `palomar/ATRSpan/comparator.json`. No service-specific CLI is invented here. Inspect elaboration diagnostics, compare each independent Challenge/Solution environment, and run NanoDa before calling any proof kernel verified.

The intended permitted axioms are `propext`, `Quot.sound`, `Classical.choice`. Actual dependencies have not been extracted. No custom source axiom is declared; Challenge holes are intentional and excluded from the development admission count.

## Checks actually performed

The README lists executable exact star, basis, full-tree, upper-constraint, nonsingular-domain and residual regressions. Their reports are included. Source consistency and metadata checks are replayed with:

```sh
python3 lean/scripts/sync_palomar.py --check
python3 lean/scripts/sync_atr_palomar.py --check
python3 checks/check_package.py
python3 checks/build_submission.py --check
```

All twelve numbered paper claims map to the 43 explicit targets. Synchronizers compare definitions and theorem headers byte-for-byte against generated canonical copies; this checks source alignment, not Lean elaboration. The PDF is compiled and rendered for visual inspection.

## Completion still open

Lean/compiler/kernel and Comparator/NanoDa checks, independent human/expert review, publication-priority review and external Palomar upload remain open. The original scientific question also retains a matching formal proof for the recorded stationary covarion transfer, broader nonstationary variants and calibrated SPIn integration. The package records those boundaries explicitly and does not represent them as completed.
