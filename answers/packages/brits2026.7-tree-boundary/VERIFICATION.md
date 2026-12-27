# Verification

Run these checks from the package root. The Lean toolchain, Mathlib revision and dependency commits are pinned by [lean-toolchain](lean/lean-toolchain), [lakefile.toml](lean/lakefile.toml) and the [manifest](lean/lake-manifest.json). The metadata check uses PyYAML and jsonschema. The executable examples use the Python standard library.

```sh
python -B checks/verify.py
python -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
```

`checks/catalogue.py` checks the shared targets, statement order, wrapper generation, audit import list and pins. The schema option validates [formalization.yaml](lean/palomar/BoundaryTrees/formalization.yaml) and its statement alignment. The Lean audit uses `collectAxioms` on the declaration closure of the library and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Benchmark holes are confined to Challenge. The proof comparison checks direct references inside every labeled proof against dependencies derived from the imported proof bodies.

The Comparator driver requires the local `leanexport` and `lake comparator` commands and the pinned `nanoda_bin` and `con-ron` executables. It exports Challenge and Solution independently from the build, then checks the targets with Lean, NanoDa and verified Con-Ron. The local build, axiom audit, target comparison and proof routes passed.

The exact Python checks compare positive-star conditions with the full local Fourier equations, test stochastic inequalities, verify obstructions and check both pre- and post-composition channels across a bridge. The local switch calculation is compared to direct joint-switch enumeration. Rational powers are checked by a direct character product, including unused ports and nonidentical local table sizes. Ordinary-state pruning gives independent pattern distributions for the Kimura sunlet and the incompatible JC cherries. Their transformed probabilities agree with direct switch calculations.

The paper can be built with `tectonic docs/paper.tex`. The [proof map](docs/FORMALIZATION.md) separates the Lean statements from the source interpretation and implementation details.
