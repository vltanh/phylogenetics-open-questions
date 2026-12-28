# Verification

## Formal proof

Start in the package root with the [pinned Lean toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json) and Python 3.10 or later.

```sh
python3 -B checks/sync_palomar.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
```

The [synchronization check](checks/sync_palomar.py) verifies the definitions and statements of the [Challenge](lean/palomar/FixedLeafSymmetry/Challenge.lean), [Solution](lean/palomar/FixedLeafSymmetry/Solution.lean), [Comparator targets](lean/palomar/FixedLeafSymmetry/comparator.json) and [audit](lean/scripts/Audit.lean) against the proof sources. The build has intentional placeholder warnings in the separate Challenge. The library and Solution contain proofs throughout.

The audit imports each library module and the Solution with proof bodies visible. It runs `collectAxioms` on every declaration, including private helpers and auxiliaries. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. It records the dependencies of the labelled results in `lean/.lake/route_deps.tsv`. The [route check](checks/check_routes.py) compares those dependencies to the numbered references in each TeX proof, grouping targets with a shared manuscript label. The [proof map](docs/FORMALIZATION.md) gives the scope and the names.

Local Comparator accepted the Solution with Lean, NanoDa and verified Con-Ron. The [replay script](checks/comparator.py) uses the pinned toolchain's primitives and fresh local exports. It requires `leanexport` and `lake comparator` in the Lake environment.

## Finite verification

Run with Python assertions enabled. These programs use the standard library.

```sh
python3 -B census.py 2 5
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/multigraph.py | diff -u checks/multigraph-results.json -
```

The [census](census.py) orders the vertices by longest-path layer and parent list, canonically labels each class after directed colour refinement and counts the minimizing permutations. The [simple checks](checks/verify.py) compare group orders with direct type-preserving permutations, compare published counts and weights, test the explicit permutation chains and serial insertions, and check the marked rank-three identity and the growth inequality. For each nonempty tier the checks compute total variation from the absolute mass differences and test the rigid-class formula under its stated hypothesis. See [recorded results](checks/results.json). For the example with two leaves and rank five the total is 86453 and the reciprocal weight is 85448.

The [multigraph checks](checks/multigraph.py) permit repeated parents when output capacity allows. They verify degrees and acyclicity, enumerate automorphisms on symmetric examples, and fold every minimum-support nonidentity automorphism found. The decoder reads the neighbourhood records from an initial marked vertex and compares the reconstructed isomorphism class with the original. The checks suppress and restore doubles and marked tree-to-reticulation arcs, test insertions on unordered arc pairs, verify the finite counting inequalities and check the distinctness of crossed expansions of rigid classes. The [records](checks/multigraph-results.json) include the rank lost in each fold. Different minimum-support automorphisms can give different folds of the same class.

## Standalone archive

```sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

The [archive tool](checks/package_submission.py) compares the member list, each file and the checksum. Running without `--check` builds the archive from the manuscript, code, tests, license and proof sources.
