# Verification

Run from the package root with the [pinned toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). Python checks use assertions.

## Lean, metadata and manuscript

```sh
python3 -B checks/catalogue.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [catalogue check](checks/catalogue.py) compares the exports with the target list, checks the immutable dependency pins and runs [synchronization](checks/sync_palomar.py) in check mode. With PyYAML and jsonschema installed, `python3 -B checks/catalogue.py --schema` validates the metadata and its statement alignment against the [local schema](checks/palomar-v0.4.schema.json).

The [Challenge](lean/palomar/CoopSplitRefinement/Challenge.lean) contains the definitions and proof placeholders for the targets. These account for the intentional Lake warnings. The [Solution](lean/palomar/CoopSplitRefinement/Solution.lean) imports the proofs. The [audit](lean/scripts/Audit.lean) runs `collectAxioms` on library declarations, including auxiliary and private declarations, and the Solution exports. It permits only `propext`, `Quot.sound` and `Classical.choice`. The [numbered reference check](checks/check_routes.py) compares the proof dependencies of the [TeX manuscript](docs/paper.tex) with the audit output in `lean/.lake/route_deps.tsv` and checks coverage by the [proof map](docs/FORMALIZATION.md).

Comparator accepted the solution with Lean, verified Con-Ron and NanoDa. The [local replay](checks/comparator.py) expects `leanexport`, `lake comparator` and the kernel executables of the pinned toolchain. It exports both modules with the primitive targets for this toolchain. The [PDF](docs/paper.pdf) can be built with `tectonic docs/paper.tex`.

## Executable mathematical checks

```sh
python3 -B checks/verify.py
```

* [Nested A2 call](checks/cascade.py) derives endpoint orders, scans, projected splits and polygon edges from the input. It exhausts smaller partitions, checks successive face merges in each removal order, tests the perimeter routes, and verifies the leaf placement using integer determinants. It compares components before and after every subdivision order, tests the budget obstruction and computes shortest distances at unit and unequal prices.
* [Metric realization](checks/verify.py) constructs the second example directly from gap pairs. It checks the tight-step criterion and the barriers after edge deletions, compares the exact distance formula to shortest paths at reproducible positive weight samples, and tests the cuts and gap for every order. Rational arithmetic checks the plane drawing and the interior segment midpoints.
* [Drawing choices](checks/choices.py) compares the Boolean pair tests to direct segment tests on every selection for both the prescribed drawing and a degenerate assignment.

The finite weight samples check the examples. The universal weighted statements use Lean proofs.

## Standalone archive

```sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

The [archive check](checks/package_submission.py) compares member names, file contents and checksum. Without `--check` it creates the archive from the manuscript, documentation, checks, proofs and license.
