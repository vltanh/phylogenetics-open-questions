# Verification

The [proof map](FORMALIZATION.md) relates the paper to finite Lean statements. The [source audit](SOURCE_AUDIT.md) describes the model, the objective and the source of the complexity assumption.

## Executable graph checks

Use Python 3.10 or later, with assertions enabled, from the package directory.

```sh
python3 -B checks/verify.py --exhaustive
python3 -B checks/reduction.py --exhaustive
python3 -B checks/approximate.py
```

[verify.py](../checks/verify.py) checks the five-taxon witnesses by switching trees and independent directed-path enumeration. It tests the switching-square obstruction, attachment subsets, grafted tree groups, complete triplet masks on three taxa, reflective inputs generated through one reticulation on four taxa, and run deletion and insertion. A second reticulation in a caterpillar fixture separates the first retained stem from its successor, forcing a relabelling during insertion. The exhaustive mode constructs an optimum witness on the gap profile and excludes exact reflection by enumerating all topological orderings of binary networks on those labels with at most two reticulations.

[reduction.py](../checks/reduction.py) computes the input masks directly from the ordered sites, builds both the exact graph and the cover-dependent containing graph, then checks the graph rows by tracing lineages upward. At each step it chooses a deepest vertex in a fixed topological order and branches over its possible parents. Once two lineages meet the orientation is determined. A processed vertex can never be revisited by an active lineage, so the choices extend to a switching. On the smallest fixture the checks compare this computation with full switching enumeration. Single-exit blocks at the root and on a pendant edge exercise both trimming cases.

[approximate.py](../checks/approximate.py) recovers the cubic construction from nonnegative integer taxon names. Its tests permute names on shortened ladders, reject a deleted row, compare sampled queries in the reconstructed networks, and check the component rule on all labelled cubic graphs of order six. Cover extraction uses a full-length pair of witnesses for an edge. The public decoder expects the full fixed length.

For short ladder fixtures the tests compare every row, including all simple graphs on three vertices and their covers in exhaustive mode. For the full parameters of the reduction the tests check the graph bounds, extract covers and compare systematic endpoint queries and reproducible samples. Listing a full large table can be expensive. The following example queries it lazily.

```sh
cd checks
python3 -B - <<'PY'
from reduction import Instance, charge_sets, oracle
data = Instance(2, [(0, 1)], 1)
net = data.witness({0})
query = (data.static[None, 0], data.static[None, 1], data.edge[0, 0, 0])
assert data.row(query) <= oracle(net)(query)
print(charge_sets(data, net))
PY
```

For solver inputs use integer leaf names, with the smaller member of the close pair first. The caller of `solve_reflective` supplies the promise of exact realizability. For a dense input with uniform SN quotients that lacks this promise, `solve` uses direct local enumeration. Both routines return a `Network`.

## Lean and metadata

Run in [lean](../lean) with the pinned toolchain. PyYAML and jsonschema support the manuscript and metadata checks.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true ../checks/Examples.lean
python3 -B ../checks/catalogue.py
python3 -B -c 'import json, yaml, jsonschema; jsonschema.validate(yaml.safe_load(open("palomar/ReflectiveLevel/formalization.yaml")), json.load(open("../checks/palomar-v0.4.schema.json")))'
```

The [Lean examples](../checks/Examples.lean) instantiate the Vertex Cover equivalence at yes and no thresholds of the same graph, evaluate the reduction parameters and check the differing five-taxon row. The [catalogue checker](../checks/catalogue.py) verifies signatures, target coverage, manuscript labels, metadata and dependency pins.

For direct theorem dependencies set `ROUTE_CHECK` to the path of `route_check.py` from formalize-math-paper. The audit produces `.lake/route_deps.tsv`.

```sh
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B "$ROUTE_CHECK" extract ../docs/paper.tex | sed 's/[[:space:]]*$//' | diff -u ../docs/paper_routes.tsv -
python3 -B "$ROUTE_CHECK" check ../docs/paper_routes.tsv --accept ../docs/route_differences.tsv --all -v
```

For [Comparator](../lean/palomar/ReflectiveLevel/comparator.json), use a trusted local build with `leanexport`, Comparator, `nanoda_bin` and `con-ron` installed.

```sh
python3 -B ../checks/comparator.py
```

## Document and archive

Compile the [TeX source](paper.tex) with Tectonic. To check the [source archive](../submission/palomar-source.tar.gz) and [digest](../submission/SHA256SUMS), run from the package directory.

```sh
python3 -B checks/package.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

Without `--check` the script writes the deterministic source bundle with the manuscript, Lean project, documentation and executable checks. The paths inside the package use the same directory structure as the checkout.
