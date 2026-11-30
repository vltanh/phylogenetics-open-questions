# Palomar handoff

Status: **Partial catalogue question; Claimed complete positive five-component inverse.**

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. Paper and six numbered results
are in `docs/`; implementation proofs are in `lean/FiveCycle/`. The independent Challenge has only
Mathlib imports and shared explicit definitions. Its25 intentional holes are the targets; the Solution
and implementation have no intentional proof holes or custom axioms.

## Reproducible source checks

```bash
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/check_package.py
```

The checked-in metadata uses official formalization.yaml v0.4. Lean is pinned to
`leanprover/lean4:v4.37.0-rc1`; Mathlib's manifest revision is
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator is available in the pinned Lean/Lake version;
no separate Comparator dependency is claimed.

## Formal validation still to run

From `lean/`, in an environment with the pinned dependencies:

```bash
lake update
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FiveCycle/comparator.json
```

Review dependency-pin changes if running `lake update`; preserve the checked-in manifest for the
recorded version. Check all actual transitive axioms and confirm Comparator and enabled NanoDa results.
Only `propext`, `Quot.sound`, and `Classical.choice` are permitted by the comparator configuration.
Challenge and Solution declarations share the `FiveCycleChallenge` namespace in separate modules.
`python lean/scripts/sync_palomar.py --check` verifies literal statement identity and shared definitions.

Provide the complete directory, paper PDF/TeX, `formalization.yaml`, comparator JSON, Challenge,
Solution, source modules and pins to Palomar. No external submission, acceptance, or human endorsement
has occurred. The current validation is independent mathematical/source review and exact arithmetic
checks, **not** successful Lean compilation or kernel proof verification.
