# Verification

The [proof map](docs/FORMALIZATION.md) connects the numbered results to the Lean declarations. The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin the compiler and dependencies. Use Python 3.11 or later with PyYAML and jsonschema for the metadata check. The mathematical examples and solver need only the Python standard library.

## Reproduce the checks

Run from the package root. On the catalogue copy, check the [source archive](palomar-source.zip) before rebuilding the paper.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.sha256
```

The following commands work in the package and in the extracted archive.

```sh
python3 -B checks/check_package.py
(
  cd lean &&
  lake build &&
  lake env lean -DwarningAsError=true scripts/Check.lean &&
  lake env lean -DwarningAsError=true scripts/Audit.lean
)
python3 -B checks/verify.py --check
python3 -B checks/palm_checks.py
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

To render the [paper](docs/paper.tex), use `tectonic docs/paper.tex`. To regenerate the archive after editing the package, use `python3 -B checks/build_archive.py`.

## Proof interfaces and trust

The [Challenge](lean/palomar/StarStickiness/Challenge.lean) imports Mathlib. Its definitions come from the marked block in [Model](lean/StarStickiness/Model.lean) and its theorem bodies are placeholders for comparison. The [Solution](lean/palomar/StarStickiness/Solution.lean) repeats the statements and supplies proofs from the library. The [synchronization check](checks/sync_palomar.py) matches signatures, model text, targets and audit imports. Run it with `--check` to check without writing.

The [signature check](lean/scripts/Check.lean) instantiates the stated results against the public interface. The [audit](lean/scripts/Audit.lean) imports all proof modules and runs `collectAxioms` on their declarations and those of the Solution. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It records direct dependencies between indexed declarations in `lean/.lake/route_deps.tsv`. The [route check](checks/check_routes.py) compares these dependencies with proof citations in the manuscript, grouped by result label. This comparison checks the structure of the proofs. Reading the hypotheses and conclusions is necessary to check their mathematical correspondence.

The [Comparator driver](checks/comparator.py) exports the configured targets from the local Lake build and checks their types and dependencies, using Lean, NanoDa and verified Con-Ron. Its [configuration](lean/palomar/StarStickiness/comparator.json) and [formalization metadata](lean/palomar/StarStickiness/formalization.yaml) use paths relative to the Lean project.

## Independent finite checks

The [clock tests](checks/verify.py) enumerate pair subsets and leaf partitions, compare the flow and closure decisions with direct rational losses, verify allocation balance and test sharpness on permutation orbits. The seeded run is checked against [its output](checks/results.json).

The [four-point tests](checks/palm_checks.py) reconstruct each cone program from its quartet choices and check the returned radii, dual multipliers and gradient identities. They enumerate ordered tangent rays on small instances independently of the solver's linear feasibility tests. The examples include competing cone minima, a strict nonglobal local minimum, an atom with vanishing pulls, pendant translations and distant contamination. Additional cases exercise intersecting quartets, zero weights and changes of projective representative.

Lean verifies the mathematical characterization by finite contact systems and the statistical criteria. The Python implementation, running times and individual numerical examples are checked separately. Identifying the projective four-point model with tree metrics uses the characterization cited in the paper. The negative neighborhood results use a coupling and a direct contaminated-loss comparison. Their interpretation in Wasserstein and total variation distances follows from the definitions.
