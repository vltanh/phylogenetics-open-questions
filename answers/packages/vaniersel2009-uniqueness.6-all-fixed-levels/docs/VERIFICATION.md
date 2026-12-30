# Verification

Run the checks from the package root. The [toolchain](../lean/lean-toolchain) and [Lake manifest](../lean/lake-manifest.json) pin the Lean compiler and dependency revisions. The test programs use Python 3.10 or later with assertions enabled. The metadata audit needs PyYAML and jsonschema. The kernel comparison uses the toolchain's export program, Comparator, NanoDa and Con-Ron.

```sh
python3 -B checks/check.py
python3 -B checks/sync_palomar.py --check
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/audit_package.py
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

[Challenge](../lean/palomar/AllLevelsAPX/Challenge.lean) contains the intentional statement placeholders. [Solution](../lean/palomar/AllLevelsAPX/Solution.lean) supplies proofs from the library. The [declaration audit](../lean/scripts/Audit.lean) applies `collectAxioms` to every local library and Solution declaration, including private and generated declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Comparator](../checks/comparator.py) obtains fresh exports of the independent interfaces and replays them with Lean's default kernel, NanoDa and verified Con-Ron.

[The package audit](../checks/audit_package.py) checks the metadata schema, theorem headers, target map, imported modules, manuscript labels and revision pins. [The reference check](../checks/check_routes.py) compares the numbered citations in each proof with the Lean dependencies in `lean/.lake/route_deps.tsv`. It groups targets belonging to one numbered statement. To compile the manuscript and compare the citations with the independent route checker, set `ROUTE_CHECK` to its path.

```sh
tectonic docs/paper.tex
python3 -B "$ROUTE_CHECK" extract docs/paper.tex | sed 's/[[:space:]]*$//' | diff - docs/paper_routes.tsv
python3 -B "$ROUTE_CHECK" check docs/paper_routes.tsv --deps lean/.lake/route_deps.tsv --all
```

## Finite models

[The graph tests](../checks/check.py) enumerate reduced level-one networks on the frame leaves by recursive root splits and galls. They check containment of the entire positive profile, the label symmetries of the level-two frame and alternative placements for the sink and comparison markers. A separate depth-first search checks the maximal biconnected blocks, exit counts and level. Other tests enumerate switching displays on one-blob realizations, exercise nested frames whose comparisons share endpoints, and check order recovery on relabelled competitors. The switching counts are compared directly with the manuscript table. The fallback order is tested on every simple orientation of subgraphs on four vertices, and the gap calculation uses rational arithmetic. The shear tests use exact integer cut comparisons. The cover tests exercise both reduction maps, including the tight star example.

[The example](../algorithms/transfer.py) accepts a level and JSON arc list. An optional list of distinct priorities gives an order. The explicit switching oracle is for finite tests. Its running time grows exponentially with the total number of reticulations. The rank computation uses reachability only.

```sh
python3 -B algorithms/transfer.py 1 '[[0,1],[1,2],[2,0]]' --ranks '[2,0,1]'
python3 -B algorithms/transfer.py 2 '[[0,1],[1,2],[2,0]]' --mode linked
```

## Package integrity

Run these commands on the distributed files before regenerating the paper.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/package_submission.py --check
```

The extracted [source archive](../palomar-source.zip) includes a manifest. To reproduce the bundle outside the source tree, run `python3 -B checks/package_submission.py --write --destination ../bundle` from the extracted root. The archive excludes the Lake build tree and local caches.
