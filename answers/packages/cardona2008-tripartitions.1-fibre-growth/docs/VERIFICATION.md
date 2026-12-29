# Reproducing the checks

Run the following from the package root with Python 3.10 or later and assertions enabled. The metadata check uses PyYAML and the schema check uses jsonschema. The [toolchain](../lean/lean-toolchain) and [manifest](../lean/lake-manifest.json) pin Lean and the dependency sources.

~~~sh
python3 -B checks/verify.py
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
meta = Path("lean/palomar/TripartitionFibres/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(meta.read_text()), json.loads(schema.read_text()))
PY
python3 -B checks/package.py --check
~~~

The [interface generator](../checks/sync_palomar.py) reads the public target signatures. The [Challenge](../lean/palomar/TripartitionFibres/Challenge.lean) contains statement placeholders and shares only definitions with [Solution](../lean/palomar/TripartitionFibres/Solution.lean). The [application check](../lean/scripts/Check.lean) instantiates the statements independently against Solution. The [audit](../lean/scripts/Audit.lean) imports the proof library and Solution and checks every declaration, including generated and private declarations, with `collectAxioms`. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. It writes `lean/.lake/route_deps.tsv`, which [check_routes.py](../checks/check_routes.py) compares with the manuscript, the [proof map](FORMALIZATION.md) and the target manifest.

With the Comparator and Lean export tools available in the Lake environment, run `python3 -B checks/comparator.py`. The [driver](../checks/comparator.py) uses separate exports from a trusted local build and invokes NanoDa and verified con-ron.

The [graph checks](../checks/verify.py) enumerate labelled binary tree-child networks through four leaves by hybrid insertion. The isomorphism key orders vertices by reachable cluster and longest depth from the root. Equal-cluster vertices form a chain, so those depths are distinct within each cluster. Grouping the graphs by their computed descriptors tests the class count and the effect of both weight schemes. Explicit paths check the longest hybrid counts. Independent completion and word tests examine the factorial family, hidden donors and arbitrary indegrees. Use `python3 -B checks/verify.py --emit` to print the computed [results](../checks/results.json).

Compile [the manuscript](paper.tex) with `tectonic docs/paper.tex`. The [archive builder](../checks/package.py) uses sorted entries and fixed timestamps. Running it without `--check` writes the source bundle and its digest.
