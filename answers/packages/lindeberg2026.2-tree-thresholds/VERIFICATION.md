# Verification

Run from the package root with Python 3.10 or later, using ordinary assertion checking.

```sh
python3 -B checks/verify.py
python3 -B checks/networks_check.py
python3 -B checks/pairs_check.py
python3 -B checks/sync_palomar.py --check
```

[Tree checks](checks/verify.py) enumerate labelled tree topologies through five leaves and compare the optimal combinatorial height with the saturation output on seeded inputs. They enumerate bounded integer ultrametrics through four leaves and compare the pointwise maxima to the worklist distances. The output is recorded in [results.json](checks/results.json).

[Network checks](checks/networks_check.py) enumerate acyclic networks by topological order through three leaves, with nonempty-subset witness size as the cutoff. They compare feasibility on all raw relations on the proper pairs and all choices of unoriented comparability and incomparability between distinct proper pairs. Seeded tests include singletons. They check the degrees of constructed witnesses and compute LCAs independently by intersecting ancestor sets. Additional checks cover DAGs with multiple roots, undefined LCAs, complete profiles on four leaves, the delayed network construction, reticulation stacks and the class examples. The output is recorded in [network-results.json](checks/network-results.json).

[Binary size checks](checks/pairs_check.py) enumerate binary networks on at most three leaves in reverse topological order and compare the optimum with the profile solver. For four leaves they compare local obstructions on all choices of supported pairs with the subset scan. For full profiles on at most four leaves they compare the named-set test to the general subset test. They check forced intervals through ten leaves by reconstructing descendant sets from the output arcs. The single-leaf instance uses an isolated vertex.

## Lean

[The toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin Lean and Mathlib. Under `lean/` run

```sh
lake build
lake env lean scripts/Audit.lean
python3 -B ../checks/check_routes.py
cd ..
python3 -B checks/comparator.py
python3 -B checks/build_archive.py --check
```

The Challenge imports only definition modules and uses intentional placeholder proofs. The Solution imports the proof library. The build succeeds with only those Challenge warnings. The [audit](lean/scripts/Audit.lean) imports the library modules and the Solution with all declaration bodies visible, runs `collectAxioms` on every declaration and writes the target dependencies to `.lake/route_deps.tsv`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [route check](checks/check_routes.py) compares the direct references in each labelled proof in [the manuscript](docs/paper.tex) with the Lean dependencies grouped by the same label.

Local Comparator accepted the [Solution](lean/palomar/TreeThresholds/Solution.lean) against the [Challenge](lean/palomar/TreeThresholds/Challenge.lean) using Lean, NanoDa and verified Con-Ron. The [configuration](lean/palomar/TreeThresholds/comparator.json) names the targets. The [proof map](docs/FORMALIZATION.md) specifies what is inside the formal checks.
