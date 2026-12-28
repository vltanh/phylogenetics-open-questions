# Verification

Use the [pinned Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). Run from the package root with Python 3.11 or later and assertions enabled. The graph programs use the standard library. The metadata check requires PyYAML and schema validation additionally uses jsonschema.

## Proofs

~~~sh
python3 -B checks/sync_palomar.py --check
(cd lean && lake build)
(cd lean && lake env lean -DwarningAsError=true scripts/Audit.lean)
(cd lean && lake env lean -DwarningAsError=true scripts/Check.lean)
python3 -B checks/check_routes.py
(cd lean && python3 -B scripts/update_metadata.py --check)
python3 -B - <<'PY'
import json, jsonschema, yaml
from pathlib import Path
metadata = Path("lean/palomar/CoopMinimumFaces/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(metadata.read_text()), json.loads(schema.read_text()))
PY
~~~

[The synchronization check](checks/sync_palomar.py) compares the [inventory](lean/scripts/targets.json) with the signatures in [Main](lean/CoopMinimumFaces/Main.lean), [Challenge](lean/palomar/CoopMinimumFaces/Challenge.lean), [Solution](lean/palomar/CoopMinimumFaces/Solution.lean), the [comparison configuration](lean/palomar/CoopMinimumFaces/comparator.json) and the audit imports. Proof placeholders belong to Challenge. [Check.lean](lean/scripts/Check.lean) uses the supplied statement types as independent applications of the Solution and evaluates indexed-map examples in the kernel.

[The axiom audit](lean/scripts/Audit.lean) imports the library and Solution with bodies visible. It runs `collectAxioms` on every declaration, including private and generated declarations. It fails on missing modules, missing Solution targets or dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. It writes the proof dependencies in `lean/.lake/route_deps.tsv`. [The route check](checks/check_routes.py) compares these dependencies to the numbered proofs, the [reference table](docs/paper_routes.tsv) and [proof map](docs/FORMALIZATION.md).

## Executable tests

~~~sh
python3 -B checks/verify.py
python3 -B checks/test_fillings.py
python3 -B checks/boundary_dual.py checks/example.json
python3 -B checks/fillings.py checks/example-metric.json
python3 -B checks/fillings.py --contour checks/example-metric.json
~~~

- [The disk conversion tests](checks/verify.py) use stars, cycles with leaves, rectangular grids and reflected rotations. They compare shortest paths, exact residual minimum cuts, enumeration of all optimal hidden sides, nesting of the smallest sides and distances after reverse dualization.
- [The filling tests](checks/test_fillings.py) exhaust diagonal supports through seven taxa. They check the metric inequalities, the independent conflict-graph test through rank two, and every interval implication system on the constructed walks. Through six taxa, the checks compare longest matchings with direct separator enumeration and the geodesic algorithm with the contour algorithm on every distinct requirement table. They recompute generated boundary tables by breadth-first search. Independent shelling tests triangulate concentric rings, flip diagonals, select feasible demands and check the resulting weighted dual by exact minimum cuts.
- [Area tests](checks/area.py) compare the local determinants, variation on each edge, signed boundary sum, monotonicity identity and lower bound on the optimum. They also check the cycle formulas directly and the distance guarantees of collars around smaller disks.
- End-to-end tests use exact rational weights, including empty supports and zero distances between different taxa. They compare the weighted dual's shortest paths and minimum cuts against the input. Invalid matrix and embedding representations are rejected. The hexagon input has minimum cost three by the argument in the paper.

The search implementations favor explicit witnesses for small instances. [The contour program](checks/contours.py) computes signed distance envelopes from the representative graph, and [the geodesic program](checks/fillings.py) reuses boundary tables across queries in the same process.

## Local comparison and archive

With Lean export, Comparator, Nanoda and Con-Ron in the Lake environment, the local replay and source archive checks are

~~~sh
python3 -B checks/comparator.py
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
~~~

[The comparator replay](checks/comparator.py) exports the Challenge and Solution from the pinned build. [The archive check](checks/package_submission.py) compares the stored source bundle with the standalone project, documentation, checks and licenses. Lake artifacts and Python caches are excluded.
