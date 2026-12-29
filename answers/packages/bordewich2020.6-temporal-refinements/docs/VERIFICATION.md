# Verification

Run from the package root. The [toolchain](../lean/lean-toolchain) pins Lean 4.37.0-rc1 and the [Lake manifest](../lean/lake-manifest.json) pins Mathlib and its dependencies. Comparator replay uses the matching export program, NanoDa and Con-Ron. The mathematical checks need Python 3.10 or later. The metadata checks additionally use PyYAML and jsonschema.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/catalogue.py
python3 -B checks/comparator.py
```

The [mathematical checks](../checks/verify.py) compare the [solver](../algorithm/temporal.py) with direct enumeration of deletions and donor subsets on small profiles. They compare minimum covers with exhaustive covers, test every interval of each computed chart, and recover clades from all parent choices of every returned graph. They check tree-child, temporal inequalities, degree constraints, optimal rank and the binary cap. The inputs include unresolved rows, induced conflicts, defective intervals, long caterpillars, large numerical labels and the star family.

The [audit](../lean/scripts/Audit.lean) applies Lean's `collectAxioms` to every declaration of each proof and definition module and [Solution](../lean/palomar/TemporalRefinement/Solution.lean), including private and generated declarations. It permits `propext`, `Classical.choice` and `Quot.sound`. [Challenge](../lean/palomar/TemporalRefinement/Challenge.lean) deliberately uses `sorry` for the independent statements. The [Comparator runner](../checks/comparator.py) exports both interfaces afresh and invokes Lean's default kernel, NanoDa and verified Con-Ron.

The [catalogue check](../checks/catalogue.py) verifies the statement map, schema, signatures, audit imports, paper labels and dependency pins. After a declaration audit it compares the generated edges in `lean/.lake/route_deps.tsv` with the [manuscript reference table](paper_routes.tsv). To extract and compare proof citations directly with the route checker, set `ROUTE_CHECK` to the checker script and run

```sh
python3 "$ROUTE_CHECK" extract docs/paper.tex | sed 's/[[:space:]]*$//' | diff - docs/paper_routes.tsv
python3 "$ROUTE_CHECK" check docs/paper_routes.tsv --deps lean/.lake/route_deps.tsv --all
```

For the release package run

```sh
sha256sum -c submission.sha256
sha256sum -c MANIFEST.sha256
python3 -B checks/package.py
```

An extracted archive has its own manifest. To reproduce the bundle outside that source tree run `python3 -B checks/package.py --write --destination ../bundle`. The [builder](../checks/package.py) excludes caches, build outputs and the archive itself.
