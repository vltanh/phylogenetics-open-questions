# Palomar submission package

Status: **Partial research result; source-reviewed, uncompiled proof draft.** This is a prepared package, not an external submission.

Use project path `gavryushkin2016.2-prior-continuity/lean` in the repository, or `lean` after unpacking this directory. The bundle `palomar-submission.zip` contains the complete question directory without transient TeX output or the archive itself.

- Challenge: `PriorContinuity.Challenge`
- Solution: `PriorContinuity.Solution`
- Namespace: `PriorContinuityChallenge`
- Comparator: `lean/palomar/PriorContinuity/comparator.json`
- Metadata: `lean/palomar/PriorContinuity/formalization.yaml`, official schema v0.4.
- Lean/Mathlib: `v4.37.0-rc1`, with lockfile.
- Targets: 33, covering the eight numbered manuscript theorems.

The Challenge imports only Mathlib. Its deliberate `sorry` placeholders are the 33 independent targets. The standalone Solution repeats all definitions and proofs and imports no Challenge or canonical project module. `checks/verify.py` checks exact replay and all signatures. The canonical library and Solution contain no proof holes or custom axioms. A successful Lean elaboration and axiom audit have not been performed.

Reproduce local non-compilation checks:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/build_archive.py --check
```

Future machine-validation gate:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PriorContinuity/comparator.json
```

Standard axioms allowed by Comparator are `propext`, `Classical.choice`, `Quot.sound`. The prepared audit prints actual dependencies; these have not been measured by an executable run. Independent mathematical and publication-priority review should accompany any submission. No authors were contacted and no endorsement is implied.
