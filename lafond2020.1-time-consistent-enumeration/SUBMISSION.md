# Palomar submission preparation

The project follows `fischer2025-perfect.3-fixing-taxon-extremum`.

| Item | Path relative to this directory |
|---|---|
| Lean project | `lean/` |
| Challenge | `lean/palomar/TimeConsistentEnumeration/Challenge.lean` |
| Solution | `lean/palomar/TimeConsistentEnumeration/Solution.lean` |
| Comparator | `lean/palomar/TimeConsistentEnumeration/comparator.json` |
| Metadata | `lean/palomar/TimeConsistentEnumeration/formalization.yaml` |
| Manuscript | `docs/paper.pdf` |
| Source archive | `submission.zip` |

Lean and Mathlib are pinned to `v4.37.0-rc1`, with the reference dependency manifest. The archive includes source proofs, manuscript, exact Challenge/Solution targets, metadata, official v0.4 schema and reproduction scripts. Downloaded dependencies and compiler caches are excluded.

## Source checks

```sh
python3 checks/verify.py
python3 checks/triple_code.py
python3 checks/audit.py
python3 checks/package.py
```

## Pending kernel and Comparator preflight

Compilation was not required and has not been performed. Before describing the draft as kernel-verified, or submitting to a service that requires a successful build, run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TimeConsistentEnumeration/comparator.json
```

Comparator permits only `propext`, `Quot.sound` and `Classical.choice`; NanoDa is enabled in the configuration. These settings have not been executed. The Challenge imports model definitions rather than the research-result proofs. Only the Challenge contains intentional proof holes.

No submission, acceptance, independent human review or executed axiom report is claimed. The metadata and paper state the formal scope and all cited background contracts explicitly.
