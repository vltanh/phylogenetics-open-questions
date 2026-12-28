# Verification

Run the commands from the package root. The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and Mathlib. The executable checks use Python 3.10 or later and the standard library, with assertions enabled. The metadata check uses PyYAML, and schema validation uses jsonschema.

## Lean and alignment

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
meta = Path("lean/palomar/CoverTransfer/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(meta.read_text()), json.loads(schema.read_text()))
PY
~~~

[The interface check](checks/sync_palomar.py) compares the [target signatures](lean/scripts/targets.json), [Challenge](lean/palomar/CoverTransfer/Challenge.lean), [Solution](lean/palomar/CoverTransfer/Solution.lean), [comparison configuration](lean/palomar/CoverTransfer/comparator.json) and the import and declaration lists of the [audit](lean/scripts/Audit.lean). Proof placeholders belong to Challenge. [Check.lean](lean/scripts/Check.lean) independently applies Solution at the required types.

The audit imports the library and Solution with declaration bodies visible. It invokes `collectAxioms` on each declaration, including generated and private ones. A missing module, missing target or dependency beyond `propext`, `Classical.choice` and `Quot.sound` fails the check. It writes `lean/.lake/route_deps.tsv`, walking declaration dependencies up to mapped results. The [route checker](checks/check_routes.py) compares these arcs with the references in the [TeX proofs](docs/paper.tex), [reference table](docs/paper_routes.tsv) and [proof map](docs/FORMALIZATION.md). This verifies dependencies at the level of mapped results. Scope and interpretation are documented in the proof map and [source analysis](SCOPE.md).

For a local Comparator installation providing `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron`, [the replay script](checks/comparator.py) compares independent exports from the local build. Run `python3 -B checks/comparator.py` after building. It puts its temporary exports under the user's scratch directory.

## Executable checks

~~~sh
python3 -B checks/verify.py
~~~

- [Cover networks](verify.py) enumerate switchings, compare Sankoff scoring before pruning with Fitch scoring on the displayed tree, and recover covers. The structure tests check acyclicity, degrees, temporal constraints and cherry reductions independently of the gadget annotations.
- [Orchard networks](verify_orchard.py) compare full switchings to the ordered port algorithm, including repetition and formula tests. [Repair checks](verify_repair.py) compare auxiliary assignments and all-state pendant trees on multistate examples.
- [Selector checks](checks/selector.py) construct the normal networks directly and compare exact chronological scores to Boolean optima. They examine switchings, recover parents from clusters, check incidence charges on arbitrary extensions and test the LP rows, alternating demand examples and union replay.
- [Indicator checks](checks/indicator.py) generate actual hard and soft clauses. They test full and partial flags, colliding tags on unmarked roots, tracks with no labelled tips, the fresh-variable replacement and the explicit bit family.
- [Parental checks](checks/parental.py) compare the two-copy recurrence with independent assignments of every leaf to a copy. They exercise palettes, pins on shared parents, arbitrary tie resolutions within branches, compression bounds and exact likelihood numerators.
- [Terminal tests](checks/twigs.py) use integer numerators for fractional distributions, compare prefix masses and total variation, and test the forest optimization against explicit state and parent enumeration. They check rounding on supplied distributions. They do not implement an LP solver.

## Manuscript and archive

`tectonic -C docs/paper.tex` builds the paper. The [archive script](checks/package_submission.py) packs the documentation, proof library, interfaces, checks and licence. It excludes build products and Lake dependencies.

~~~sh
python3 -B checks/package_submission.py --check
sha256sum --check palomar-source.zip.sha256
~~~

`python3 -B checks/package_submission.py` generates the source archive and checksum.
