# Palomar submission package

Status: **Partial research result; source-reviewed Lean draft, uncompiled.**

Project path:

```text
gavryushkin2016.4-apartment-geodesics/lean
```

The package follows the Fischer reference layout. `palomar/ApartmentGeodesics/Challenge.lean` imports only Mathlib and exposes 51 theorem targets. `Solution.lean` independently replays the canonical definitions and proofs in the same namespace. It imports no implementation module. `comparator.json` permits only `propext`, `Quot.sound` and `Classical.choice`; that permission list has not yet been verified by execution.

`formalization.yaml` records the official v0.4 metadata format, result scope, source-only review and the geometric foundation boundary. `targets.json` records every canonical signature. `PROOF_MAP.md` must accompany any submission or review so that the abstract calibration statements are not mistaken for a completed concrete Lean model of all time-tree space.

Before submitting, run:

```sh
python3 lean/scripts/sync_formal.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ApartmentGeodesics/comparator.json
```

These Lean commands were intentionally not run during preparation. Resolve any elaboration issues and regenerate the literal replay after source changes. The archive contains the full reviewable source package, manuscript and deterministic checksum manifest. Its preparation is not an external submission and does not claim acceptance.
