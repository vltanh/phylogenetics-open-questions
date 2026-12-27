# Verification

The [proof map](docs/FORMALIZATION.md) describes the scope of Lean and the mathematical reductions in the paper. The proof library and Solution build with the pinned toolchain. The declaration audit, statement alignment, source Comparator run, manuscript dependency check and metadata schema check pass. The placeholders in Challenge specify the statements for comparison.

## Executable checks

Run these commands in the package directory with Python 3.10 or later and assertions enabled.

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/sampling.py | diff -u checks/sampling.json -
python3 -B checks/sampling.py --tex | diff -u docs/sample_rows.tex -
python3 -B code/run.py checks/six.json
python3 -B checks/flip_check.py
python3 -B code/loci.py 100 1/20 1/20
```

[The polygon checker](checks/planar_check.py) enumerates hybrid subsets and all legal triangulations of each fixed expanded polygon for $n=4,5,6$. It forms the semidirected graph, checks degrees, connectivity and absence of internal bridges, and deletes one incoming arc per hybrid in every possible way. It calculates quartet resolutions by distance sums on each switched tree. The union is compared with the gap formulas and the reconstruction. Grouping by table gives an independent minimum level for each class. The `polygons_classes_max_minimum` entries report the number of polygons, distinct tables at the fixed order, and maximum of their minimum levels.

For $n=4,5$ the checker considers every cyclic order, then every complete assignment of single or double rows. Acceptance, minimum level and the witness's graph support must agree with the enumeration. Further tests check the fan family switch by switch, randomized legal diagonal flips with relabeled leaves, malformed data, count thresholds and prescribed-level failures. For larger random instances the distance test uses just the parent choices of the queried leaves in the tree skeleton. Pendant lengths cancel from the four-point comparisons.

[The low-level checker](checks/verify.py) compares the chord and star test with exact switching distances for cycles and chorded cycles on four to eight leaves and on randomized larger instances. It checks shared centers and ambiguous tables. The [sampling experiment](checks/sampling.py) uses a fixed random seed. Every locus supplies one switched tree for all rows. The script distinguishes rejection from acceptance in another class and checks the graph of every accepted reconstruction. The generated table in the manuscript summarizes [the outcomes](checks/sampling.json).

[The flip check](checks/flip_check.py) constructs the triangulations, computes distances on the dual graph after each switch and checks visibility of each private key. It compares complete quartet observations on shared revelation records, computes margins with rational weights, and checks the randomized guessing expression by exhaustive enumeration of trial records. It verifies that the [sampling calculator](code/loci.py) respects the integer inequalities.

## Formal checks

From `lean/`, use the [Lean instructions](lean/README.md) to build and check the signatures and metadata. For the schema check install PyYAML and jsonschema. Comparator replay requires a local installation of its export and kernel tools.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
python3 -B -c 'import json, yaml, jsonschema; jsonschema.validate(yaml.safe_load(open("palomar/QuartetBlob/formalization.yaml")), json.load(open("../checks/palomar-v0.4.schema.json")))'
python3 -B ../checks/comparator.py
```

The [audit](lean/scripts/Audit.lean) rejects any declaration in the library or Solution whose transitive axiom dependencies go outside the permitted list. It emits `.lake/route_deps.tsv` for comparison with [the manuscript references](docs/paper_routes.tsv). Set `ROUTE_CHECK` to the path of the formalize-math-paper script `route_check.py`. Run the commands from `lean/`.

```sh
python3 -B "$ROUTE_CHECK" extract ../docs/paper.tex | sed 's/[[:space:]]*$//' | diff -u ../docs/paper_routes.tsv -
python3 -B "$ROUTE_CHECK" check ../docs/paper_routes.tsv --accept ../docs/route_differences.tsv --all -v
```

The route check concerns direct dependencies among labeled statements. The graph-to-polygon correspondence, computational cost and interpretation under gene-tree models require separate mathematical review.

## Source bundle

Typeset [paper.tex](docs/paper.tex) in `docs/` with Tectonic and [sample_rows.tex](docs/sample_rows.tex) alongside it. From the package directory check the [source archive](palomar-source.zip) and its digest.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.sha256
```

Run the archive builder without `--check` to generate the reproducible archive from the package. It omits the local Lake build, dependency directories, Git metadata and Python bytecode caches.
