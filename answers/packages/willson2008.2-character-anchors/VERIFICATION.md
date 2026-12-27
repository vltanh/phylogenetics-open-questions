# Verification

The [proof map](docs/FORMALIZATION.md) identifies the Lean theorems and the parts of the analysis in the paper. The [source audit](SOURCE_AUDIT.md) records the model and the scope of the recognition question.

## Executable checks

From the package directory, use Python 3.10 or later with assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/enumerate_models.py
python3 -B checks/recognize.py checks/crossing.json
python3 -B checks/recognize.py --exact checks/crossing.json
python3 -B checks/solve.py checks/example.json
```

[verify.py](checks/verify.py) tests graph axioms by direct reachability and enumerates possible origins and carrier sets by checking transmission rules. It checks singleton supports and pair supports at hybrid leaves on topologically ordered graphs through six vertices. It exercises parental pools, fixed-backbone insertions and the hidden-parent ambiguity example.

[enumerate_models.py](checks/enumerate_models.py) checks the following against [recorded output](checks/results.json).

* On graphs through six vertices, assign an originating marker to each nonroot normal vertex and optionally to each hybrid. Enumerate all allowed carrier patterns for those markers. Compare the reconstructed genomes and origins with the assignments. Check the crossing criterion, orientation, full transmission, isolated recognition and graph size bound.
* For each listed sample and site size, enumerate all binary tables with an empty root row. The independent method traverses parent choices in topological order, sample placements, all allowed origin locations and all transmission patterns. It uses the sample and column counts for the size bound. Compare the entire set of graphs per table with the [search implementation](checks/recognize.py), taking a canonical minimum over permutations of hidden vertices.
* For backbones with hidden vertices through size five, try new genomes drawn from old sites and a fresh site. Recheck each extension directly against the graph and inheritance rules. Compare the feasible normal and hybrid parent lists with [solve.py](checks/solve.py).
* Exercise the query outcomes and check returned witnesses using the independent rules. Run exact searches on the hidden-parent, activity and internal-hybrid examples in the paper.

## Formal checks

Run from `lean/` with the pinned toolchain. Install PyYAML and jsonschema for metadata and schema checks.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B ../checks/catalogue.py
python3 -B -c 'import json, yaml, jsonschema; jsonschema.validate(yaml.safe_load(open("palomar/CharacterAnchors/formalization.yaml")), json.load(open("../checks/palomar-v0.4.schema.json")))'
```

The [catalogue checker](checks/catalogue.py) checks theorem signatures, interface files, metadata, paper numbering and pinning. The [Lean instructions](lean/README.md) explain why the Challenge interface has placeholders. The proof library and Solution pass the declaration-level axiom audit and Comparator replay with Lean, nanoda and con-ron.

For direct proof dependencies, set `ROUTE_CHECK` to the path of the formalize-math-paper script `route_check.py`. The audit generates `.lake/route_deps.tsv`.

```sh
python3 -B "$ROUTE_CHECK" extract ../docs/paper.tex | sed 's/[[:space:]]*$//' | diff -u ../docs/paper_routes.tsv -
python3 -B "$ROUTE_CHECK" check ../docs/paper_routes.tsv --accept ../docs/route_differences.tsv --all -v
```

Replay [Comparator](lean/palomar/CharacterAnchors/comparator.json) on a trusted local build with `leanexport`, Comparator and the external kernels `nanoda_bin` and `con-ron` installed.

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
