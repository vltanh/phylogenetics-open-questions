# Lean proof package

Use the [pinned toolchain](lean/lean-toolchain) and [dependency manifest](lean/lake-manifest.json) from the package root.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
```

[Challenge](lean/palomar/AggregateSplits/Challenge.lean) states the targets using the definition modules and deliberate proof holes. [Solution](lean/palomar/AggregateSplits/Solution.lean) proves the same statements from the [library](lean/AggregateSplits.lean). The declaration audit covers the library and Solution, including private dependencies. Comparator uses separate kernel exports.

* [Scope and assumptions](docs/REPORT.md)
* [Proof map](docs/FORMALIZATION.md) and [statement table](docs/theorem-map.tsv)
* [Reproduction guide](docs/VERIFICATION.md)
* [Comparator configuration](lean/palomar/AggregateSplits/comparator.json) and [formalization metadata](lean/palomar/AggregateSplits/formalization.yaml)
