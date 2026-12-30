# Verification

The [proof map](docs/FORMALIZATION.md) identifies the Lean statements behind the [paper](docs/paper.pdf). The structural theorems and reduction are Lean verified. The computational complexity conclusions use the explicit encoding and running-time argument in the paper and the cited NP-completeness of graph 3-colorability. The source and mathematical review is automated.

## Executable checks

From the package root run

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/conflicts_test.py
python3 -B checks/sync_palomar.py --check
python3 -B checks/build_archive.py --check
```

[The graph checks](checks/verify.py) compare a direct transitive-closure calculation with the solver's strict comparisons. An independent depth-first block decomposition checks the vertex-deletion formula, including bridge edges, cut vertices, hybrid sinks and DAGs with several roots. The lower-bound tests use fixed row vertices across DAGs in topological order. Pairwise common ancestors suffice for the antichain test.

For small simple graphs the checks enumerate colorings independently of the search in [coloring.py](code/coloring.py), verify the raw relation against the witness, extract a coloring by actual reachability and compare both costs to the optimum. Small-table completion tests allow arbitrary compatible signatures. Projection tests enumerate marked subsets and inclusion-minimal admissible diagrams. They check reachability, the majority-triple property for unmarked hybrids and the private two-edge paths for unmarked nonhybrids. A branching example exercises the case where suppressing a nonhybrid would increase level.

[The partial membership checks](checks/conflicts_test.py) enumerate completions directly, identify the connected components of intersecting mixed signatures and recompute costs from the output arcs. They include empty active sets, contradictory data and a prescription for which no completion achieves both separate minima. The archive check compares the checksum, member list and contents with the source package.

[The verifier](code/verifier.py) accepts explicit vertices, arcs, an injective map from leaf names to vertices, raw comparisons and optional incomparabilities through `verify`. Its command line reads the self-contained solver output, whose leaf names are the vertices. It checks the supplied data directly and ignores reported optimality fields. The negative cases include forbidden equality, missing and nonunique LCAs, incomparable tests violated by equality, budget failures, directed cycles and an absent common root. The [results](checks/results.json) record the deterministic run. Finite tests do not establish the universal bounds.

## Lean and Comparator

Use the pinned [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). The build and audit run from the Lean directory.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
```

The audit imports all library modules and the Solution with proof bodies visible. It runs `collectAxioms` transitively for their declarations, including private and auxiliary declarations, allowing only `propext`, `Classical.choice` and `Quot.sound`. The deliberate proof omissions belong to the independent Challenge. Its imports expose the definitions and Mathlib. The [synchronization check](checks/sync_palomar.py) compares generated statement signatures, Solution applications, audit imports and Comparator targets with the library sources.

The local [Comparator replay](checks/comparator.py) uses fresh exports from a trusted Lake build and requires `leanexport`, Comparator, NanoDa and Con-Ron on the toolchain path. The verified Con-Ron mode, NanoDa and Lean's default kernel accepted the Solution. The [configuration](lean/palomar/AnchoredHybrids/comparator.json) lists the target declarations. The [metadata](lean/palomar/AnchoredHybrids/formalization.yaml) uses the [v0.4 schema](checks/palomar-v0.4.schema.json).

The audit writes `lean/.lake/route_deps.tsv`. The [paper routes](docs/paper_routes.tsv) record references within the proof environments of [paper.tex](docs/paper.tex). The direct dependencies agree after grouping the Lean statements under their TeX labels.
