# Verification

From the package root run the following. The metadata check uses PyYAML and jsonschema. The mathematical examples require only the Python standard library.

```sh
python -B checks/verify.py
python -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
```

[lean-toolchain](lean/lean-toolchain), [lakefile.toml](lean/lakefile.toml) and the [manifest](lean/lake-manifest.json) pin Lean, Mathlib and dependencies. The [local checker](checks/catalogue.py) checks statement order and consistency of the generated wrappers, audit imports and [formalization metadata](lean/palomar/DistanceMoments/formalization.yaml). The [audit](lean/scripts/Audit.lean) imports the proof bodies and calls `collectAxioms` on all project declarations. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. Proof holes occur only in the benchmark Challenge. The [proof reference checker](checks/check_routes.py) compares TeX references inside each numbered proof to the dependencies recorded by Lean.

The [Comparator driver](checks/comparator.py) requires `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` from the pinned toolchain. It exports Challenge and Solution separately, then checks with Lean, NanoDa and verified Con-Ron. The build, axiom audit, Comparator and proof reference checks passed.

The [exact checks](checks/verify.py) use direct display enumeration and a separate contrast decoder. They test balanced switches, zero response at an intermediate port, distinct choices of hybrid, ordinary tree inputs, multiple cycle sizes, shared hybrid bridges, and changes of length preserving the mean. Noise tests include a discrete distribution matching centered normal moments through order four and an asymmetric distribution. The examples reconstruct the graph and a positive representative and compare its law with the exact input. Finite report enumeration checks population risk, empirical loss reversals, posterior normalization, alias odds and the affinity bound.

Build the [manuscript](docs/paper.tex) with `tectonic docs/paper.tex`. The [proof map](docs/FORMALIZATION.md) specifies which empirical and implementation interpretations are outside the Lean targets.
