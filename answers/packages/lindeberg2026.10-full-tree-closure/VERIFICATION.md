# Verification

Run the executable checks from the package root with Python 3.10 or later and ordinary assertion checking.

```sh
python3 -B checks/verify.py
python3 -B checks/networks_check.py
python3 -B checks/sync_palomar.py --check
```

[Tree checks](checks/verify.py) derive LCAs independently from root-to-leaf paths. They compare the proposed generator with the literal closure rules, check every raw return-path test and repeat the calculation on a tree reconstructed from the explicit order. The fixtures exercise all unordered rooted tree shapes without unary vertices through eight leaves, seeded multifurcations, unary chains and invalid input. On at most three leaves they exhaust smaller sets of comparisons after omitting redundant singleton loops. The reticulate family checks use direct inclusion of the pair clusters. The recorded output is in [results.json](checks/results.json).

[Network checks](checks/networks_check.py) enumerate candidate profiles through four leaves and recover the LCA order of each successful network by intersecting ancestor sets and testing minimality. On at most two leaves they intersect the full orders realizing every raw input. On three leaves they do so for inputs of size at most three. These finite intersections are compared with literal saturation and with the mask implementation. A star fixture violates raw faithfulness while preserving saturation.

The circuit checks compare trap hitting with iterative activation on all parent sets of the admissible digraphs on three and four nodes, using one ordering of each parent set. They delete each forced arc from the full relation and check the resulting saturation. Cubic tests include the complete graph, a complete bipartite graph, prisms and the Petersen graph. They check the graph witness, cover encoding and projection, and the additive gap on seeded generators. The greedy approximation tests recover the circuit from a permuted full order, check classical closure, and bound the output cardinality. With the cubic graph given, the generator size is checked against the exact vertex-cover optimum. See [network-results.json](checks/network-results.json).

## Lean and Comparator

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin the Lean and Mathlib versions. Start in the package root.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
cd ..
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
python3 -B checks/build_archive.py --check
```

The [Challenge](lean/palomar/FullTreeClosure/Challenge.lean) imports definitions and uses intentional statement placeholders. The build has only those warnings. The [Solution](lean/palomar/FullTreeClosure/Solution.lean) and proof library use no placeholders. The [audit](lean/scripts/Audit.lean) imports all library modules and the Solution with proof bodies visible. It runs `collectAxioms` transitively on every declaration and records target dependencies in `lean/.lake/route_deps.tsv`. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The [route check](checks/check_routes.py) compares the direct numbered references in each manuscript proof with the dependencies in this table after grouping by manuscript label.

Local Comparator accepted the Solution against the Challenge through Lean, NanoDa and verified Con-Ron. The [replay script](checks/comparator.py) exports the declarations in the [configuration](lean/palomar/FullTreeClosure/comparator.json) and the pinned kernel primitives. The [proof map](docs/FORMALIZATION.md) describes the representation and scope.
