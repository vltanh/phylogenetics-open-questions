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
meta = Path("lean/palomar/BlockParsimony/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(meta.read_text()), json.loads(schema.read_text()))
PY
~~~

[The interface check](checks/sync_palomar.py) compares the [target signatures](lean/BlockParsimony/Main.lean), [Challenge](lean/palomar/BlockParsimony/Challenge.lean), [Solution](lean/palomar/BlockParsimony/Solution.lean), [comparison configuration](lean/palomar/BlockParsimony/comparator.json) and the import and declaration lists of the [audit](lean/scripts/Audit.lean). Proof placeholders belong to Challenge. [Check.lean](lean/scripts/Check.lean) independently applies Solution at the required types.

The audit imports the library and Solution with declaration bodies visible. It invokes `collectAxioms` on each declaration, including generated and private ones. A missing module, missing target or dependency beyond `propext`, `Classical.choice` and `Quot.sound` fails the check. It writes `lean/.lake/route_deps.tsv`, walking declaration dependencies up to mapped results. The [route checker](checks/check_routes.py) compares these arcs with the references in the [TeX proofs](docs/paper.tex), [reference table](docs/paper_routes.tsv) and [proof map](docs/FORMALIZATION.md). This verifies dependencies at the level of mapped results. Scope and interpretation are documented in the proof map and [source analysis](SOURCE_AUDIT.md).

For a local Comparator installation providing `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron`, [the replay script](checks/comparator.py) compares independent exports from the local build. Run `python3 -B checks/comparator.py` after building. It puts its temporary exports under the user's scratch directory.

## Executable checks

~~~sh
python3 -B checks/verify.py
python3 -B checks/check_augment.py
~~~

- [The checks](checks/verify.py) enumerate all switchings on small networks, score the resulting trees by the Fitch set recurrence and compare each with the [forest recurrence](checks/forest.py). They enumerate admissible assignments for single sites under a shared switch and test joint optimization with pinned internal words, including coupled parent choices on conflicting splits.
- [The bridge decomposition](checks/network.py) is compared with connectivity after deleting each undirected edge. Single-exit contractions are checked by lifting witnesses and matching each switching's score. The examples include adjacent reticulations, a unary root, serial one-exit parts and a network with no arc.
- [The word algorithm](checks/solve.py) is compared to explicit Hamming transforms and full switching enumeration. Tests include permuted symbols, repeated sites, wildcard observations, arbitrary masks, weights, forced parents, empty blocks and a nested family with many reticulations. Every result checks the original masks and selected incoming charges. The example code keeps explicit tuples for the word alphabet, using \(O(bp^b)\) space in addition to the tables.
- [Voting and branching](checks/forest.py) are checked against exact optima, including interruption under a node budget. Tests verify the tension identity and the multiplicative guarantee. [Layer checks](checks/scheme.py) cover pinned boundaries, zone sizes, pinned assignment optima and stability under short shifts. The weighted long-path example exercises the full shift bound. The [stopping theorem](lean/BlockParsimony/Rounds.lean) bounds the number of best shifts using the initial cost. Zero-weight columns are checked against explicit enumeration.
- [Transfer tests](checks/check_augment.py) enumerate matchings, check the co-parent and vertical clocks, and rescore each block by exact switching optimization. They test the savings comparison on ranked trees and an abstract tight example, as well as a block where joint transfers improve on every singleton.

## Manuscript and archive

`tectonic -C docs/paper.tex` builds the PDF. The [archive script](checks/package.py) packs the proof sources, checks, documentation and licence with fixed entry times. It omits Lake build products and dependency directories.

~~~sh
python3 -B checks/package.py
(cd submission && sha256sum --check SHA256SUMS)
~~~

`python3 -B checks/package.py --write` generates the source archive and checksum.
