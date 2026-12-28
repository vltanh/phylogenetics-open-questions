# Verification

Run from the package root using the [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). The executable Python checks use Python 3.10 or later with assertions enabled.

## Kernel and statement checks

```sh
python3 -B checks/sync_palomar.py --check
(cd lean && lake build)
(cd lean && lake env lean -DwarningAsError=true scripts/Audit.lean)
(cd lean && lake env lean -DwarningAsError=true --run scripts/Check.lean)
python3 -B checks/check_routes.py
```

[The statement inventory](lean/scripts/targets.json) records the library module, theorem and manuscript label in comparison order. The [synchronization check](checks/sync_palomar.py) compares the independently imported [Challenge](lean/palomar/LevelOneCover/Challenge.lean) and [Solution](lean/palomar/LevelOneCover/Solution.lean) interfaces with the library signatures, the [Comparator target list](lean/palomar/LevelOneCover/comparator.json) and the audit. The Challenge imports the shared definition files and has statement placeholders. These account for the corresponding Lake warnings. The Solution imports the proved library.

[Audit.lean](lean/scripts/Audit.lean) imports the library and Solution with declaration bodies visible. It calls `collectAxioms` for every declaration, including private and auxiliary declarations, and checks for missing modules and comparison targets. It accepts only `propext`, `Classical.choice` and `Quot.sound`. It writes `lean/.lake/route_deps.tsv`, tracing through local helper declarations until the next mapped result. [The route inventory](lean/scripts/routes.json) includes internal lemmas used by several public proofs. The [route check](checks/check_routes.py) groups mapped dependencies by manuscript claim and compares them with the actual references in each proof, the [extracted routes](docs/paper_routes.tsv) and the [proof map](docs/FORMALIZATION.md).

[Check.lean](lean/scripts/Check.lean) runs the marked search on a singleton, shortcut galls, the ternary root example and the missed quartet. It compares the corresponding representative and simultaneous searches on selected inputs. The library proofs of the explicit examples use kernel evaluation and symbolic arguments for arbitrary representations of the target trees.

## Independent graph checks

```sh
python3 -B checks/verify_general.py
python3 -B checks/verify.py
```

[The general checks](checks/verify_general.py) compare direct arc-subset enumeration of one-parent parts with switchings and nonempty masks. They enumerate complete effective rows and test all displayed targets on the fixtures. Direct simultaneous reduction, memoized mask search and survivor-aligned search must agree. Each success is replayed against the actual target, tracking the projection of the hierarchy at every pick. For each row and possible survivor, the converted row must preserve every hit ending at that label. For each failure the test checks the trap and rejects a deliberately emptied certificate. The tests include stacks, multifurcations, a higher-indegree reticulation, references without a move and the distinct root conventions. At cut arcs they compare all projected targets and hits, including omitted ports, and check the minimum failure size against a lifted obstruction.

[The binary level-one checks](checks/verify.py) exercise the directed gall decomposition, orient the picks of constructed rows for displayed restrictions, verify common surviving labels and check forced failures on lifted triples. Direct search provides a cross-check on small examples. The running-time claims in the manuscript refer to the described algorithms and state bounds, independently of the Python implementations.

## Metadata, manuscript and local comparison

The metadata checks use PyYAML and jsonschema. Tectonic compiles the manuscript with TikZ. The [local replay script](checks/comparator.py) requires `leanexport` and `lake comparator` in the Lake environment. It supplies the primitive declarations of the pinned Lean version and uses NanoDa and verified Con-Ron as external kernels.

```sh
(cd lean && python3 -B scripts/update_metadata.py --check)
python3 -B - <<'PY'
from pathlib import Path
import json
import jsonschema
import yaml

metadata = Path("lean/palomar/LevelOneCover/formalization.yaml")
schema = Path("checks/palomar-v0.4.schema.json")
jsonschema.validate(yaml.safe_load(metadata.read_text()), json.loads(schema.read_text()))
PY
tectonic docs/paper.tex
python3 -B checks/comparator.py
```

## Standalone source archive

```sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

The [archive tool](checks/package_submission.py) checks paths, exact source bytes and digest. Running it without `--check` builds the archive using the manuscript, library, metadata, executable checks, license and guides. Recompiling the PDF can change its bytes, so verify a distributed archive against the distributed files.
