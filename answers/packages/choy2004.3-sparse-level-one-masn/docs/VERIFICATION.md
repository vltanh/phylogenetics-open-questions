# Verification

Run from the package root. The Lean toolchain must match [lean-toolchain](../lean/lean-toolchain). Lake uses [pinned dependencies](../lean/lake-manifest.json). Comparator replay requires the matching Lean export, NanoDa and Con-Ron binaries. The mathematical checks need Python 3.10 or later. The metadata checks additionally use PyYAML and jsonschema.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/catalogue.py
python3 -B checks/comparator.py
```

The [mathematical checks](../checks/verify.py) compare explicit parent selections and every retained label subset on small inputs with the dense, sparse and separator scores. They validate the emitted tree against both switched languages and test every implicit entry of the compressed table. Cases include direct gall arms, hybrid leaves, shared sink and split vertices, unary roots, long arms, deep caterpillars and a strict gain from a crossed lookup. Independent ancestor sets check ranks, legal descriptors and separator bounds.

The [audit](../lean/scripts/Audit.lean) applies Lean's `collectAxioms` to every declaration in the proof library and [Solution](../lean/palomar/SparseMasn/Solution.lean), including private and generated declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [Challenge](../lean/palomar/SparseMasn/Challenge.lean) intentionally uses `sorry` for the independent statements. The [replay](../checks/comparator.py) exports both interfaces afresh, checks Comparator and runs the default Lean kernel, NanoDa and verified Con-Ron. The [catalogue check](../checks/catalogue.py) validates the declaration map, target signatures, schema, manuscript labels and dependency pins.

The [audit](../lean/scripts/Audit.lean) writes declaration dependencies to `lean/.lake/route_deps.tsv`. The [paper route table](paper_routes.tsv) records the references in each proof. With the route checker available, run the following from the package root.

```sh
python3 "$ROUTE_CHECK" check docs/paper_routes.tsv --deps lean/.lake/route_deps.tsv --all
```

For a release package with its archive and checksum present, run `python3 -B checks/package.py`. An extracted source archive can be repacked to a fresh directory with `python3 -B checks/package.py --write --destination ../bundle`. The builder excludes build products, caches and the archive itself.
