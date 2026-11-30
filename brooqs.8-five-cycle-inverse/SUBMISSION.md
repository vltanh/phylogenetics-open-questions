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


## Six-component extension handoff

The independent `SixCycle.Challenge` and `SixCycle.Solution` modules add 14 targets; comparator configuration is `lean/palomar/SixCycle/comparator.json`, metadata `lean/palomar/SixCycle/formalization.yaml`, and axiom audit `lean/scripts/AuditSix.lean`. Run the exact arithmetic checks first:

```sh
python3 checks/verify_six_cycle.py
python3 checks/verify_six_symbolic.py
python3 code/six_cycle.py examples/six_cycle.json
python3 lean/scripts/check_six_extension.py
```

Then from `lean/`: `lake build`, `lake env lean scripts/AuditSix.lean`, and `lake env lake comparator --config=palomar/SixCycle/comparator.json`. **These Lean commands are instructions, not executed checks.** The NMSC reduction is a cited model prerequisite; the Lean draft proves algebraic six-contrast facts, not a full graph-to-stochastic-model reduction. External Palomar submission has not occurred.

## Universal-cycle extension handoff (November 30)

- Manuscript: `docs/general_cycle.md`; exact inverse: `code/general_cycle.py`
- Complete independent rational checks: `checks/verify_general_cycles.py` and `checks/verify_aggregation.py`
- Lean source: `lean/GeneralCycle/{Defs,Main}.lean`; 14 new source-level targets
- Challenge and Solution: `lean/palomar/GeneralCycle/`
- Comparator: `palomar/GeneralCycle/comparator.json`
- Metadata: `palomar/GeneralCycle/formalization.yaml`
- Static source audit: `lean/scripts/check_general_extension.py`, axiom script `lean/scripts/AuditGeneral.lean`

Commands from the question directory:
```sh
python3 checks/verify_general_cycles.py
python3 checks/verify_aggregation.py
python3 lean/scripts/check_general_extension.py
cd lean
lake build
lake env lean scripts/AuditGeneral.lean
lake env lake comparator --config=palomar/GeneralCycle/comparator.json
```

**The first three are standalone checks; the Lean compilation/axiom audit/Comparator/NanoDa commands have not been run.** The general-cycle source proves algebraic components of the inverse; the universal quartet partition-count lemma and Hoeffding step are mathematical proofs in the paper but are not kernel-formalized. The three scoped packages jointly include **53** Palomar proof-draft targets. No Palomar submission or acceptance is claimed.
