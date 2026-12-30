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
meta = Path("lean/palomar/FixedTreeParsimony/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(meta.read_text()), json.loads(schema.read_text()))
PY
~~~

[The interface check](checks/sync_palomar.py) compares the [target signatures](lean/FixedTreeParsimony/Main.lean), [Challenge](lean/palomar/FixedTreeParsimony/Challenge.lean), [Solution](lean/palomar/FixedTreeParsimony/Solution.lean), [comparison configuration](lean/palomar/FixedTreeParsimony/comparator.json) and the import and declaration lists of the [audit](lean/scripts/Audit.lean). Proof placeholders belong to Challenge. [Check.lean](lean/scripts/Check.lean) independently applies Solution at the required types.

The audit imports the library and Solution with declaration bodies visible. It invokes `collectAxioms` on each declaration, including generated and private ones. A missing module, missing target or dependency beyond `propext`, `Classical.choice` and `Quot.sound` fails the check. It writes `lean/.lake/route_deps.tsv`, walking declaration dependencies up to mapped results. The [route checker](checks/check_routes.py) compares these arcs with the references in the [TeX proofs](docs/paper.tex), [reference table](docs/paper_routes.tsv) and [proof map](docs/FORMALIZATION.md). This verifies dependencies at the level of mapped results. Scope and interpretation are documented in the proof map and [source analysis](SOURCE_AUDIT.md).

For a local Comparator installation providing `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron`, [the replay script](checks/comparator.py) compares independent exports from the local build. Run `python3 -B checks/comparator.py` after building. It puts its temporary exports under the user's scratch directory.

## Executable checks

~~~sh
python3 -B checks/verify.py
~~~

- [The graft tests](checks/verify.py) enumerate rooted binary topologies, build the transfer edges on padded caterpillars, check clock inequalities and compare the retained rooted topology. Anchor-rooted targets are tested on binary patterns for equality of padded scores. Arbitrary switchings are tested for the score bound after restriction.
- [The reduction checks](checks/test_exact.py) enumerate sets of marked branches on small species trees. They require precisely the intended one-per-row choices to survive the forcing columns and compare guard costs with the orientation tests. [The encoding](checks/reduction.py) supplies explicit pendant witnesses. The tests check every assignment of the selected graph examples, including loops, repeated edges and distinct-row padding.
- [Direct enumeration](checks/direct.py) builds subdivision arcs from endpoint placements and checks cycles and clock constraints by contracting equalities. The path condition uses a separate traversal with a bit recording whether a tree edge has occurred since the last co-parent jump. Each selected switching is scored by a recursive tree sum. This checks both the legality and the price of the candidates returned by [directed messages](checks/one_transfer.py).
- [The placement tables](checks/exact.py) are checked by direct enumeration and replay of the returned route and switching masks. The tests cover independent and common blocks, constant sites in the same alignment as informative ones, repeated placements on an edge and the distinction between co-parent, vertical and combined clocks. [The pendant layers](checks/layers.py) are checked by explicit reconstruction of each target topology. Reciprocal transfers use the path and co-parent checks, and the dual-clock spacer construction uses a separate subdivision immediately above each recipient.

## Manuscript and archive

`tectonic -C docs/paper.tex` builds the PDF. The [archive script](checks/package.py) packs the proof sources, checks, documentation and licence with fixed entry times. It omits Lake build products and dependency directories.

~~~sh
python3 -B checks/package.py
(cd submission && sha256sum --check SHA256SUMS)
~~~

`python3 -B checks/package.py --write` generates the source archive and checksum.
