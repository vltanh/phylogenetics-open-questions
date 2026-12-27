# Reproducing the checks

Run the commands from the package root. The probability checks use only the Python standard library. The metadata tools use PyYAML and jsonschema. The Lean project pins its toolchain and Mathlib revision.

## Executable checks

```sh
python3 -B checks/verify.py
python3 -B checks/network.py
python3 -B checks/rotation.py
```

[verify.py](../checks/verify.py) evaluates ordinary-state probabilities by pruning the switched trees with rational transitions. It tests leaf permutations, sign-sensitive trinet equality, both crossed cuts, repeated rates and a tied F81 fixture with independently recovered partition weights. The unequal-rate fixtures have positive off-diagonal rates and tie in every nonconstant pair mode. The theta and triangle comparison uses the full ordinary probability table.

[rotation.py](../checks/rotation.py) uses a Kimura quartet whose pair operators are scalar on the nonconstant subspace. It rotates modes with unequal eigenvalues on an internal edge, compares trinet verdicts and checks cut contraction for every ordering.

[network.py](../checks/network.py) computes exact four-leaf distributions from a cactus with a long cycle, triangles and a tree fork. It checks that deleting different taxa gives identical overlapping trinet tensors. The [sector decoder](../src/sectors.py) receives the trinet failures and quarnet verdicts. Its output is compared with the sectors and cyclic adjacency read from the graph by deleting the corresponding sites. The [moment decoder](../src/gtr_quarnets.py) uses a supplied orthogonal stationary basis, including bases with nonunit norms.

## Library and kernel replay

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true ../checks/Examples.lean
python3 -B ../checks/catalogue.py
python3 -B -c 'import json, yaml, jsonschema; jsonschema.validate(yaml.safe_load(open("palomar/GTRQuarnets/formalization.yaml")), json.load(open("../checks/palomar-v0.4.schema.json")))'
python3 -B ../checks/comparator.py
cd ..
```

The Challenge interface contains the deliberate proof holes of the comparison protocol. Solution imports the implementation. [Audit.lean](../lean/scripts/Audit.lean) runs `collectAxioms` on every declaration in the library and Solution, including private helpers, verifies the required declarations and writes `.lake/route_deps.tsv`. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. [catalogue.py](../checks/catalogue.py) checks the pinned dependencies, statement map, schema inputs and audit coverage.

The local [Comparator runner](../checks/comparator.py) uses the pinned toolchain's `leanexport`, `comparator`, `nanoda_bin` and `con-ron` executables. It exports Challenge and Solution independently with the primitive dependencies and runs verified replay against fresh exports. The [configuration](../lean/palomar/GTRQuarnets/comparator.json) specifies the targeted statements and permitted axioms. The runner needs the local Comparator tools installed.

## Manuscript, routes and archives

With Tectonic available, render from `docs` using `tectonic paper.tex`. For proof dependency checks set `ROUTE_CHECK` to the path of the formalize-math-paper `route_check.py` utility.

```sh
cd lean
python3 -B "$ROUTE_CHECK" extract ../docs/paper.tex | sed 's/[[:space:]]*$//' | diff -u ../docs/paper_routes.tsv -
python3 -B "$ROUTE_CHECK" check ../docs/paper_routes.tsv --accept ../docs/route_differences.tsv --all
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
cd ..
python3 -B checks/build_submission.py --check
sha256sum -c submission.zip.sha256
```

The route table groups computational helpers by the paper results they implement. The accompanying explanations record where a more general lemma supplies the local step directly. For a separate reproducible build, run `python3 -B checks/build_submission.py --destination PATH` with an empty output directory. The archive check compares each member with the source and validates the manifest and ZIP checksum.
