# Reproducing the checks

Run the following from the package root using Python 3.10 or later and keep assertions enabled. The metadata check uses PyYAML and the schema check uses jsonschema. The [toolchain](../lean/lean-toolchain) and [manifest](../lean/lake-manifest.json) pin Lean and the dependency sources.

~~~sh
python3 -B checks/verify.py --check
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
meta = Path("lean/palomar/MarkedSplits/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(meta.read_text()), json.loads(schema.read_text()))
PY
sha256sum -c MANIFEST.sha256
~~~

The [interface generator](../checks/sync_palomar.py) reads the public target signatures. The [Challenge](../lean/palomar/MarkedSplits/Challenge.lean) contains statement placeholders. It shares the graph, port, strict-chain and order data with [Solution](../lean/palomar/MarkedSplits/Solution.lean). The [application check](../lean/scripts/Check.lean) instantiates the statements independently against Solution. The [audit](../lean/scripts/Audit.lean) imports the proof library and Solution and checks every declaration, including generated and private declarations, with `collectAxioms`. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. It writes `lean/.lake/route_deps.tsv`, which [check_routes.py](../checks/check_routes.py) compares with the manuscript, the [proof map](FORMALIZATION.md) and the target manifest.

With the Comparator and Lean export tools available in the Lake environment, run `python3 -B checks/comparator.py`. The [driver](../checks/comparator.py) uses separate exports from a trusted local build and invokes NanoDa and verified con-ron.

The [reference checks](../checks/verify.py) use the [stored examples](../checks/examples.json). They exercise marker labels colliding with input names, missing colours, tight-signature messages, shared-path propagation and the rank cost of undecided matches. The cover test compares the augmenting path algorithm with exhaustive vertex covers. Further checks construct the overlap of ordinary maximal chains, restore a collapsed strict chain and a common cherry, and search on a prescribed forest with a long unchanged side. Encoded-answer tests reconstruct ordinary network degrees, acyclicity and all switching clades from binary records alone. The tests include binary taxon names with a bit length greater than a machine word.

Run `python3 -B checks/verify.py --check --slow` for the unrestricted local port exploration on the rank-two triple example with the backbone shortcut disabled. The finite examples are independent of Lean's proofs. The [solver](../algorithm/search.py) uses recursive generators and is intended for small instances. Its implementation is subject to Python's recursion and memory limits.

Compile [the manuscript](paper.tex) with `tectonic docs/paper.tex`. The [archive builder](../checks/package.py) uses sorted entries and fixed timestamps. With the standalone archive present, `python3 -B checks/package.py --check` compares file contents, paths and checksums. In an extracted archive use `sha256sum -c MANIFEST.sha256` at its root. The zip file and its outer digest are distributed alongside the sources. Run `python3 -B checks/package.py` to write the package from the sources.
