# Verification

The [proof map](docs/FORMALIZATION.md) identifies the Lean theorems and the parts of the analysis in the paper. The [source audit](SOURCE_AUDIT.md) records the model and the scope of the fixed-parameter question.

## Executable checks

From the package directory, use Python 3.10 or later with assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/solve.py checks/dense.json
python3 -B checks/solve.py checks/macro.json
```

[verify.py](checks/verify.py) checks all nonempty resolution subsets on three labels and all dense profiles on four labels. For the latter it considers every reduction order, compares terminal forms up to permutations, checks feasibility of reduced instances against tree and one-hybrid oracles and verifies tree lifts. The one-hybrid oracle inserts donor and recipient subdivisions on rooted trees. The exact solver instead enumerates internal vertices in topological order with labelled leaves last.

The [graph routines](checks/witnesses.py) validate binary degrees and acyclicity, delete candidate bridges to compute level, enumerate switchings and compare ancestral path intersections to recover displayed triplets. The checks exercise the universal construction through eight taxa. They compare separated, original-sibling and general paired witnesses on all binary macro trees through four labelled modules. Larger examples exercise intervening side branches. The cap-four and cap-five tests cover individual caterpillars, a balanced tree where pairing is tight and grafted caterpillars. Each graph is checked against the complete set of required resolutions. The [dense example](checks/dense.json) includes a contraction and a graft, and the [macro example](checks/macro.json) uses a level-three pair across a contracted sibling subtree.

## Formal checks

Run from `lean/` with the pinned toolchain. Install PyYAML and jsonschema for metadata and schema checks.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true ../checks/Examples.lean
python3 -B ../checks/catalogue.py
python3 -B -c 'import json, yaml, jsonschema; jsonschema.validate(yaml.safe_load(open("palomar/HybridBudget/formalization.yaml")), json.load(open("../checks/palomar-v0.4.schema.json")))'
```

The [catalogue checker](checks/catalogue.py) checks theorem signatures, interface files, metadata, paper numbering and pinning. The [Lean instructions](lean/README.md) explain why the Challenge interface has placeholders. The [executable Lean examples](checks/Examples.lean) exercise singleton optimization, switching display and the separate cap and total tests.

For direct proof dependencies, set `ROUTE_CHECK` to the path of the formalize-math-paper script `route_check.py`. The audit generates `.lake/route_deps.tsv`.

```sh
python3 -B "$ROUTE_CHECK" extract ../docs/paper.tex | sed 's/[[:space:]]*$//' | diff -u ../docs/paper_routes.tsv -
python3 -B "$ROUTE_CHECK" check ../docs/paper_routes.tsv --accept ../docs/route_differences.tsv --all -v
```

Replay [Comparator](lean/palomar/HybridBudget/comparator.json) on a trusted local build with `leanexport`, Comparator and the external kernels `nanoda_bin` and `con-ron` installed.

```sh
python3 -B ../checks/comparator.py
```

## Standalone package

Compile [the TeX source](docs/paper.tex) in `docs/` with Tectonic. Verify the [archive](submission/palomar-submission.tar.gz) and [digest](submission/SHA256SUMS) from the package directory.

```sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

The archive builder without `--check` writes the reproducible source bundle with the license, documentation, manuscript, Lean project and executable checks. Local build products, Lake dependencies, Python bytecode and Git metadata are excluded.
