# Palomar package

The project directory is `lean/`. Its toolchain and manifest pin Lean and Mathlib.

- [Metadata](lean/palomar/ScaledReconciliation/formalization.yaml)
- [Independent Challenge](lean/palomar/ScaledReconciliation/Challenge.lean)
- [Solution](lean/palomar/ScaledReconciliation/Solution.lean)
- [Comparator configuration](lean/palomar/ScaledReconciliation/comparator.json)
- [Paper-to-declaration mapping](lean/scripts/targets.json)
- [Archive](submission.zip) and [manifest](MANIFEST.sha256)

The Challenge copies the prefix-ray definitions and their well-definedness proofs, with deliberate holes for the target declarations. The Solution supplies the matching proofs. The standalone archive contains the manuscript and exact rational checks.

```sh
python lean/scripts/sync_interfaces.py --check
python checks/package.py --check
python checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
