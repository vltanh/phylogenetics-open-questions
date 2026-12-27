# Lean library

The [library](lean/HorizontalHybrid.lean) proves the graph criterion, the physical parameterization, first-coalescence bounds and finite-grid guarantees. The [proof map](docs/FORMALIZATION.md) traces the hypotheses and the boundaries of the formal statements.

Run the build and audit from the package directory.

```sh
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
```

The [Challenge](lean/palomar/HorizontalHybrid/Challenge.lean) imports [shared definitions](lean/HorizontalHybrid/Common.lean). The [Solution](lean/palomar/HorizontalHybrid/Solution.lean) calls the corresponding proved declarations. [Comparator](lean/palomar/HorizontalHybrid/comparator.json) specifies the targets and allowed axioms. The [metadata](lean/palomar/HorizontalHybrid/formalization.yaml) records statement alignment. See [verification](VERIFICATION.md) for the toolchain, checks and replay instructions.
