# Verification

Run from the package root with [the pinned toolchain](lean/lean-toolchain), the [Lake manifest](lean/lake-manifest.json), and Python 3.11 or later. Keep Python assertions enabled. The graph tests use standard-library arithmetic, and the metadata check uses PyYAML.

## Statements and proofs

~~~sh
python3 -B checks/sync_palomar.py --check
(cd lean && lake build)
(cd lean && lake env lean -DwarningAsError=true scripts/Audit.lean)
(cd lean && lake env lean -DwarningAsError=true scripts/Check.lean)
python3 -B checks/check_routes.py
(cd lean && python3 -B scripts/update_metadata.py --check)
~~~

The [inventory](lean/scripts/targets.json) gives comparison order and manuscript labels. [Synchronization](checks/sync_palomar.py) checks the signatures, comparator and audit against the inventory. The Challenge imports definition modules and contains the comparison placeholders. The Solution imports the proved library. [Check.lean](lean/scripts/Check.lean) replays the supplied research statements against the Solution and tests positive and negative finite checks.

[Audit.lean](lean/scripts/Audit.lean) imports every project module and Solution with bodies visible. It calls `collectAxioms` on each declaration, including private and generated declarations. The allowlist consists of `propext`, `Classical.choice` and `Quot.sound`. The audit fails on a missing module or Solution target. It writes `lean/.lake/route_deps.tsv`, following helper dependencies until the next mapped declaration. The [route check](checks/check_routes.py) compares these dependencies with references in the numbered proofs, [extracted routes](docs/paper_routes.tsv) and the [proof map](docs/FORMALIZATION.md).

## Executable tests

~~~sh
python3 -B checks/verify.py
python3 -B checks/test_decision.py -v
python3 -B checks/verify_network.py checks/examples/three_faces.json
python3 -B checks/verify_network.py checks/examples/four_faces.json
~~~

- [The numerical replay](checks/verify.py) reconstructs split coordinates, computes all shortest distances and verifies the fan inequalities. It independently searches disjoint-path choices for cycle, theta and figure-eight placements, including positive controls from weighted graphs.
- [The decision tests](checks/test_decision.py) compare the incident-clique criterion, event bounds and direct placement search on small split supports. They test possible cut extensions for hub paths over nontrivial supports through seven taxa, expand a long matched block, compare cell scans to all breakpoints and check price enumeration against path choices. The copy tests enumerate interval restrictions on ordered pairs, test the ladder partition on mask words and compare reduced supports with uncompressed searches. The controls include gluing, coincident labels, strict lengths, rotations, reweighting and invalid inputs.
- [The candidate verifier](checks/verify_network.py) checks a supplied rotation system and ordered matrix using exact rational shortest paths. The examples give an optimal three-face realization and a nonoptimal four-face realization. The unrestricted fallback in [decision.py](checks/decision.py) searches bounded plane maps, positive placement representatives and core paths. For speed [routing.py](checks/routing.py) uses simple-path combinations if the surviving product fits the price-vector budget. It also enumerates the actual intervals of a representative and deduplicates the resulting cut conditions. These produce the same tests as the corresponding joined summaries.

## Local comparison and archive

With `leanexport`, Comparator, Nanoda and Con-Ron available in the Lake environment, run

~~~sh
python3 -B checks/comparator.py
~~~

[The replay](checks/comparator.py) uses fresh Challenge and Solution exports and the target list in [comparator.json](lean/palomar/CoopVerify/comparator.json). It writes temporary exports outside the source tree.

~~~sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
~~~

The deterministic [packager](checks/package_submission.py) includes the standalone Lean project, license, documents and checks. Lake build products and Python caches are excluded.
