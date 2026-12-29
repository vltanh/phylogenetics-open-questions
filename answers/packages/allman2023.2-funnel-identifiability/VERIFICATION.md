# Verification

Run the commands from the package root. The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and Mathlib. The executable checks use Python 3.10 or later and the standard library, with assertions enabled. The metadata check uses PyYAML, and schema validation uses jsonschema.

## Lean and alignment

~~~sh
python3 -B checks/sync_palomar.py --check
(cd lean && lake build)
(cd lean && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/check_routes.py
(cd lean && python3 -B scripts/update_metadata.py --check)
python3 -B - <<'PY'
import json, jsonschema, yaml
from pathlib import Path
meta = Path("lean/palomar/FunnelLaws/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(meta.read_text()), json.loads(schema.read_text()))
PY
~~~

[The interface check](checks/sync_palomar.py) compares the [target signatures](lean/FunnelLaws/Main.lean), [Challenge](lean/palomar/FunnelLaws/Challenge.lean), [Solution](lean/palomar/FunnelLaws/Solution.lean), [comparison configuration](lean/palomar/FunnelLaws/comparator.json) and the import and declaration lists of the [audit](lean/scripts/Audit.lean). Proof placeholders belong to Challenge.

The audit imports the library and Solution with declaration bodies visible. It invokes `collectAxioms` on each declaration, including generated and private ones. A missing module, missing target or dependency beyond `propext`, `Classical.choice` and `Quot.sound` fails the check. It writes `lean/.lake/route_deps.tsv`, walking declaration dependencies up to mapped results. The [route checker](checks/check_routes.py) compares these arcs with the references in the [TeX proofs](docs/paper.tex), [reference table](docs/paper_routes.tsv) and [proof map](docs/FORMALIZATION.md). This verifies dependencies at the level of mapped results. Scope and interpretation are documented in the proof map.

For a local Comparator installation providing `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron`, [the replay script](checks/comparator.py) compares independent exports from the local build. Run `python3 -B checks/comparator.py` after building. It puts its temporary exports under the user's scratch directory.

## Executable checks

~~~sh
python3 -B checks/verify.py
~~~

[The checks](checks/verify.py) enumerate the gene-tree law for a five-tip network in rational arithmetic. For a population interval with survival y and three entering lineages, no merger has probability y³. Integrating the density for a specified first pair against survival of the resulting two lineages gives (y−y³)/2 for exactly that merger. The remaining mass splits equally by the first pair. Above the root each pair is equiprobable at each step. The test compares induced quartet splits with the mixture formula, inverts the contrasts, and compares the full rooted laws before and after compression. A separate construction tests directed degrees, the cycle through all reticulations, ages, route probabilities and second differences including absent knots.

## Manuscript and archive

`tectonic -C docs/paper.tex` builds the PDF. The [archive script](checks/package.py) packs the proof sources, checks, documentation and licence with fixed entry times. It omits Lake build products and dependency directories.

~~~sh
python3 -B checks/package.py
(cd submission && sha256sum --check SHA256SUMS)
~~~

`python3 -B checks/package.py --write` generates the source archive and checksum.
