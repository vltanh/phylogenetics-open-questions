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

## Reproduce verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The pinned build and bundled audit passed. To reproduce the local Comparator run that checked all eight targets with Lean's default kernel, use the installed Comparator command and `jq`:

```sh
local_config=$(mktemp --suffix=.json)
jq '.enable_nanoda = false' palomar/TimeConsistentEnumeration/comparator.json > "$local_config"
lake comparator --config="$local_config"
rm "$local_config"
```

The shipped configuration enables NanoDa replay, which remains pending. The metadata and manuscript record the formal scope and the credited background contracts.
