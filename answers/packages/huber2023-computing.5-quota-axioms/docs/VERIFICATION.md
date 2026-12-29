# Verification

Run the checks from the package root. The [toolchain](../lean/lean-toolchain) and [Lake manifest](../lean/lake-manifest.json) pin the Lean compiler and dependency revisions. The test programs use Python 3.10 or later with assertions enabled. The metadata audit needs PyYAML and jsonschema. The kernel comparison uses the toolchain's export program, Comparator, NanoDa and Con-Ron.

```sh
python3 -B checks/verify.py
python3 -B checks/axioms.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/audit_package.py
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

[Challenge](../lean/palomar/QuotaConsensus/Challenge.lean) contains the intentional statement placeholders. [Solution](../lean/palomar/QuotaConsensus/Solution.lean) supplies proofs from the library. The [declaration audit](../lean/scripts/Audit.lean) applies `collectAxioms` to every local library and Solution declaration, including private and generated declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Comparator](../checks/comparator.py) obtains fresh exports of the independent interfaces and replays them with Lean's default kernel, NanoDa and verified Con-Ron.

[The package audit](../checks/audit_package.py) checks the metadata schema, theorem headers, target map, imported modules, manuscript labels and revision pins. [The reference check](../checks/check_routes.py) compares the numbered citations in each proof with the Lean dependencies in `lean/.lake/route_deps.tsv`. It groups targets belonging to one numbered statement. To compile the manuscript and compare the citations with the independent route checker, set `ROUTE_CHECK` to its path.

```sh
tectonic docs/paper.tex
python3 -B "$ROUTE_CHECK" extract docs/paper.tex | sed 's/[[:space:]]*$//' | diff - docs/paper_routes.tsv
python3 -B "$ROUTE_CHECK" check docs/paper_routes.tsv --deps lean/.lake/route_deps.tsv --all
```

## Finite models

[Graph and quota checks](../checks/verify.py) enumerate internally disjoint directed path pairs, check arc disjointness of distinct reticulation cycles and recover strict descendants by vertex deletion. They verify the [input file](../algorithms/example.json), rational obstruction examples and least and greatest repairs on seeded weighted profiles. The [test record](../checks/results.json) contains reproducible run data.

[Coalition checks](../checks/axioms.py) enumerate all valid pairs and filter systems by the compatibility axioms on three taxa. Each bit of an integer represents a profile of three voters. For every pair of families accepting full support and rejecting empty support, the test checks the elected ordinary and reticulate parts against the enumerated compatible systems. For each failing pair of families it recovers a bad profile and makes its inputs distinct by adding voter tags. It also checks the small taxon cases, veto and anonymity conditions, integer thresholds and nonmonotone decisions.

The edit tests enumerate all candidate compatible outputs on three taxa for each system in the repair domain. They compare minimum prices and, under positive costs, all minimizers. A separate system of disjoint groups tests a simultaneous addition and deletion with several dependents of one stem.

## Package integrity

Run these commands on the distributed files before regenerating the paper.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
python3 -B checks/build_submission.py --check
```

The extracted [source archive](../submission.zip) includes a manifest. To reproduce the bundle outside the source tree, run `python3 -B checks/build_submission.py --write --destination ../bundle` from the extracted root. The archive excludes the Lake build tree and local caches.
