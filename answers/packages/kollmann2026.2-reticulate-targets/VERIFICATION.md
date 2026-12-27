# Verification

## Lean and Comparator

Run from the package root with the [pinned toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). The Python checks use Python 3.10 or later with assertions enabled.

```sh
python3 -B checks/sync_palomar.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
(cd lean && lake env lean -DautoImplicit=false -DwarningAsError=true ../checks/Examples.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [synchronization check](checks/sync_palomar.py) compares the standalone [Challenge](lean/palomar/ReticulateTargets/Challenge.lean), the [Solution](lean/palomar/ReticulateTargets/Solution.lean), the [Comparator configuration](lean/palomar/ReticulateTargets/comparator.json) and the [audit](lean/scripts/Audit.lean) with the library declarations. Only the Challenge contains statement placeholders, which account for the corresponding Lake warnings. The Solution imports the proved library.

The audit imports all library modules and the Solution with proof bodies visible. It runs `collectAxioms` on every declaration including auxiliary and private declarations. Only `propext`, `Quot.sound` and `Classical.choice` are permitted. The audit writes `lean/.lake/route_deps.tsv`. The [route check](checks/check_routes.py) groups public results by the labels of their TeX statements and compares their direct dependencies with the explicit references in the corresponding proofs. The [proof map](docs/FORMALIZATION.md) describes the underlying arguments and domain restrictions.

Local Comparator accepted the Solution with Lean, NanoDa and verified Con-Ron. The [replay script](checks/comparator.py) uses freshly exported declarations and the primitives from the pinned toolchain. It requires `leanexport` and `lake comparator` in the Lake environment.

## Executable checks

```sh
python3 -B checks/verify_exact.py
python3 -B checks/verify.py
```

* [Lean examples](checks/Examples.lean) run the Boolean decision procedure on a fork, a triangle, a diamond and a stacked-reticulation reference. The stack distinguishes the orchard and full target families. Success requires an edgeless result, even with one label.
* [General solver checks](checks/verify_exact.py) compare partial switchings with an enumeration of rooted subgraphs by arc subsets. They enumerate effective rows independently of the solver, compare coverage and rule out all smaller portfolios on the given small graphs. The tests include cases of intersecting cycles, missing targets, and families filtered independently of the row restriction. Reversing reticulation picks constructs further examples to test the singleton obstruction with a leaf or a tree below a hybrid.
* [Full-family checks](checks/verify_exact.py) compare the returned obstruction to normalized partial switchings, check that it has no effective pick and test the equivalence of level at most one with having only tree-child or only orchard subnetworks. The fixtures include intersecting cycles and obstructions above and below bridges.
* [Level-one checks](checks/verify.py) enumerate switchings and nonempty leaf subsets, test the hit constructions, and compare the recurrence with a separate cover search on the small examples. They check both ordinary and common-survivor rows, two-leaf obstruction targets and the diamond schedules. The cover search uses disjoint sets of candidate rows for a lower bound. A chain of triangles exercises indexed generation of a row in a cover too large to materialize.

## Standalone archive

```sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

The [archive tool](checks/package_submission.py) checks the member list, bytes and checksum of the standalone source archive. Running it without `--check` builds the archive from the package sources, proofs, manuscript, checks and license.
