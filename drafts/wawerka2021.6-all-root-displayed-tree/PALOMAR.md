# Palomar package

The pinned Lean build, axiom audit and default-kernel Comparator passed.
The package follows `fischer2025-perfect.3-fixing-taxon-extremum`. NanoDa
replay and external submission remain pending.

## Contents

- `docs/paper.pdf`, `docs/paper.tex`: manuscript with the formal boundary.
- `lean/AllRoot/`: reusable definitions and source proofs.
- `lean/palomar/AllRoot/Challenge.lean`: independent definitions and target
  theorem statements with intentional proof holes; imports only Mathlib.
- `lean/palomar/AllRoot/Solution.lean`: independent definitions and complete
  proofs in the same namespace; does not import the Challenge.
- `lean/palomar/AllRoot/comparator.json`: exact target names, permitted
  standard axioms, and requested NanoDa setting.
- `lean/palomar/AllRoot/formalization.yaml` records the v0.4 metadata,
  verification and source prerequisites.
- `lean/scripts/Audit.lean` reports all 20 targets' axiom dependencies.
- `submission/palomar-source.zip` and `SHA256SUMS`: deterministic source
  package and integrity record.

The two modules deliberately redeclare the same namespace in separate
compilation units. They must not be imported together. Target statements
and definitions are generated from the same reviewed source and checked
for exact textual equality. Solution helper proofs are included in full.

## Reproduce verification

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Reproduce the local Comparator check with the installed Comparator
command and `jq`:

```sh
local_config=$(mktemp --suffix=.json)
jq '.enable_nanoda = false' palomar/AllRoot/comparator.json > "$local_config"
lake comparator --config="$local_config"
rm "$local_config"
```

The shipped `palomar/AllRoot/comparator.json` enables NanoDa replay.

`regular_joint_optimality` proves the new shared-switching transfer with
the published rooted lower-bound and per-gene certificate as explicit
hypotheses. The Challenge does not assume the conclusion, the all-root
message identity, or the existence of a common optimum. The old rooted
graph/scenario correspondence is credited and outside the formal scope.
