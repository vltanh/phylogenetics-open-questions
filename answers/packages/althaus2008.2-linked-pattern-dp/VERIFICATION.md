# Verification

Use the [pinned Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). Run from the package root with Python 3.11 or later and assertions enabled. The search programs use the Python standard library and a C++20 compiler. The metadata check requires PyYAML and schema validation additionally uses jsonschema.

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
metadata = Path("lean/palomar/LinkedPattern/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(metadata.read_text()), json.loads(schema.read_text()))
PY
~~~

[The synchronization check](checks/sync_palomar.py) compares the [inventory](lean/scripts/targets.json) with the signatures in [Main](lean/LinkedPattern/Main.lean), [Challenge](lean/palomar/LinkedPattern/Challenge.lean), [Solution](lean/palomar/LinkedPattern/Solution.lean), the [comparison configuration](lean/palomar/LinkedPattern/comparator.json) and the audit imports. Proof placeholders belong to Challenge. [Check.lean](lean/scripts/Check.lean) uses the supplied statement types as independent applications of the Solution.

[The axiom audit](lean/scripts/Audit.lean) imports the library and Solution with bodies visible. It runs `collectAxioms` on every declaration, including private and generated declarations. It fails on missing modules, missing Solution targets or dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. It writes the proof dependencies in `lean/.lake/route_deps.tsv`. [The route check](checks/check_routes.py) compares these dependencies to the numbered proofs, the [reference table](docs/paper_routes.tsv) and [proof map](docs/FORMALIZATION.md).

## Executable tests

~~~sh
python3 -B checks/verify.py
python3 -B checks/benchmark.py --size 128 512 1024 --length 1000 --repeats 5
~~~

These commands use `CXX` or `g++` and build in a temporary directory. Both accept `--binary` with the path to an already built executable. Timings vary by compiler, CPU and concurrent load.

- [The independent checker](checks/verify.py) enumerates rooted recombinant trees and unrooted backbones using a fixed outgroup. It inserts the recombinant separately on every available edge, considers all distinct pairs and minimizes an explicit-state Sankoff recurrence on each display. It verifies tag paths, taxon coverage, optimal histories, row reduction and restored witnesses. A binary quartet grid exhausts length-three alignments up to sitewise state renaming at the indicated switch penalties.
- The polynomial solver's scores are compared with the exact optimum on small instances. A Kruskal computation checks the Prim weight independently. Unit-vector examples attain the spanning-tree lower certificate. The alternating quartet at fee \(1/4\) tests a difference between site order and pattern multiplicities. Direct and blocked scans are compared at every supported width on inputs that include partial words and zero columns.
- [The benchmark](checks/benchmark.py) uses the seed `1653 + n` for a local random generator. Backgrounds have a four-symbol alphabet. One case has independent uniform symbols. The other copies branching rows with probability \(1/16\) of a change per symbol. Both replace taxon zero by alternating quarters from the second and last rows. The switch penalty is \(3/4\). The output gives line-delimited JSON. Fields `direct` and `blocked` are median seconds on the same pair list. `common` measures shared preprocessing, and `prepare` includes table construction and packing. `search` gives the median full heuristic time including Prim and traceback. `value` is scaled by `den`. Each reported search witness is re-scored by direct Fitch joins on its explicit displays.

## Manuscript

From the package root, `tectonic -C docs/paper.tex` builds the PDF. The [route inventory](docs/paper_routes.tsv) gives each labelled proof and its cited results. The local route checker compares their dependencies with the proof terms, stopping at other mapped declarations. Its equality test is at the level of mathematical results. It does not check numerical complexity or establish machine-code equivalence.

## Local comparison and archive

With Lean export, Comparator, Nanoda and Con-Ron in the Lake environment, the local replay and source archive checks are

~~~sh
python3 -B checks/comparator.py
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
~~~

[The comparator replay](checks/comparator.py) exports the Challenge and Solution from the pinned build. [The archive check](checks/package_submission.py) compares the stored source bundle with the standalone project, documentation, checks and licenses. Lake artifacts and Python caches are excluded.
