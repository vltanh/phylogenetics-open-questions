# Reproducing the checks

Run the following from the package root with Python 3.10 or later, Python assertions enabled and a C++17 compiler supporting GCC or Clang bit operations. The metadata check uses PyYAML and the schema check uses jsonschema. The [toolchain](../lean/lean-toolchain) and [manifest](../lean/lake-manifest.json) pin Lean and the dependency sources.

~~~sh
python3 -B checks/verify.py --check
python3 -B checks/events.py --check
python3 -B checks/sync_palomar.py --check
(
  cd lean
  lake build
  lake env lean -DwarningAsError=true scripts/Check.lean
  lake env lean -DwarningAsError=true scripts/Audit.lean
  python3 -B scripts/update_metadata.py --check
)
python3 -B checks/check_routes.py
python3 -B - <<'PY'
import json, jsonschema, yaml
from pathlib import Path
meta = Path("lean/palomar/NetworkNodalBounds/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(meta.read_text()), json.loads(schema.read_text()))
PY
python3 -B checks/package.py --check
~~~

The [interface generator](../checks/sync_palomar.py) reads the public target signatures. The [Challenge](../lean/palomar/NetworkNodalBounds/Challenge.lean) contains statement placeholders. It shares the model, event data, first-slot existence and formulas with [Solution](../lean/palomar/NetworkNodalBounds/Solution.lean). The [application check](../lean/scripts/Check.lean) instantiates the statements independently against Solution. The [audit](../lean/scripts/Audit.lean) imports the proof library and Solution and checks every declaration, including generated and private declarations, with `collectAxioms`. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. It writes `lean/.lake/route_deps.tsv`, which [check_routes.py](../checks/check_routes.py) compares with the manuscript, the [proof map](FORMALIZATION.md) and the target manifest.

With the Comparator and Lean export tools available in the Lake environment, run `python3 -B checks/comparator.py`. The [driver](../checks/comparator.py) uses separate exports from a trusted local build and invokes NanoDa and verified con-ron.

The [family checks](../checks/verify.py) compare the directed entries and family diameters with [stored output](../checks/results.json). The [event checks](../checks/events.py) replay the [diameter computations](../checks/diameters.json), including the full arithmetic sum through four leaves and the comparison with source expansions through six. For a short check use `python3 -B checks/events.py --largest 4 --check`.

The [event stream](../checks/stream.cpp) measures distances to the constant matrices with entries two and three. The test checks the schedule count against the independent last-block recurrence, each retained matrix against a direct graph traversal and the cutoff bound against the witness distance. The [relative permutation search](../checks/relative.cpp) uses the triangle and threshold inequalities in the manuscript. It sorts representatives by decreasing distance to the constant matrix with entry two, then by off-diagonal entries in row order. Digests cover this stream of one-byte entries, with the diagonal omitted.

Set `CXX` to the compiler executable and `NODAL_SCRATCH` to an existing scratch directory to override the defaults. Omit `--check` from either enumeration command to print its JSON output.

Compile [the manuscript](paper.tex) with `tectonic docs/paper.tex`. The [archive builder](../checks/package.py) uses sorted entries and fixed timestamps. Running it without `--check` writes the source bundle and its digest.
