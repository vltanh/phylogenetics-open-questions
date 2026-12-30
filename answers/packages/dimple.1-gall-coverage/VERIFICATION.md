# Verification

[Proof map](docs/FORMALIZATION.md) · [Research context](RESEARCH_NOTE.md) · [Reference output](checks/results.json)

## Executable checks

Use Python 3.10 or later from the package root. The deterministic suite uses the standard library. Leave assertions enabled.

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
```

[Rooted restrictions](checks/verify.py) build actual directed acyclic graphs, take the path union below the lowest stable ancestor and normalize it. Label-preserving isomorphism checks compare networks and their restrictions. The fixtures exercise the hybrid marker and arm orders, missing-triple obstructions, equality under nested restriction, a common star guide at level three, weighted capacity profiles and probabilities under uniform permutations.

[Applications](checks/applications.py) enumerate small simple components, test a local guide decision and compare the hidden words and local records extracted from nested networks with their generating data. The masks vary representatives across selections. Fixtures include spurious terminal chains, a unary root and the stems of the level-three pair. The action tests compare enumerated generator classes with [Gambette's tables](https://monge.univ-mlv.fr/~gambette/ProgGenerators.php), evaluate the symmetry and moving-orbit bounds, test exposure and search for critical pairs. [Parity checks](checks/parity.py) verify a labelled graph isomorphism after each coordinate deletion. [Chain checks](checks/chain.py) test binary degrees, the absence of internal bridges, the distinguishing path length, and the explicit permutations of the normalized restrictions. Other tests exercise witness menus, rational rooted triple laws and deterministic schedules for variable set sizes. These finite checks complement the general arguments.

For the optional cleanup test use NetworkX 3.5 and a local trusted copy of [`network_util.py` at the pinned revision](https://github.com/NakhlehLab/DIMPLE/blob/ba481d859c0b43d567ff3309d7bb08fd872b3d55/src/dimple/utils/network_util.py). The [test](checks/native.py) checks its SHA-256 digest before executing the utility. It compares all nonempty selections in the one-arm fixtures to the caterpillar formula and checks a pendant example with an outside leaf.

```sh
python3 -B checks/native.py /path/to/DIMPLE/src/dimple/utils/network_util.py
```

## Lean and manuscript

Use the pinned Lean toolchain and mathlib revision. The metadata check uses PyYAML. From the package root run

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

The [Challenge](lean/palomar/GallCoverage/Challenge.lean) contains intentional proof holes. [Solution](lean/palomar/GallCoverage/Solution.lean) imports the proof library independently. The [audit](lean/scripts/Audit.lean) visits declarations in the library and Solution, including private declarations, and calls `collectAxioms`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The audit checks the required declarations and writes `.lake/route_deps.tsv`. [Paper dependencies](docs/paper_routes.tsv) list the cited results inside each numbered proof.

The interface check verifies signatures, public theorem names, [comparison order](lean/palomar/GallCoverage/comparator.json) and audit imports. The [metadata](lean/palomar/GallCoverage/formalization.yaml) aligns each comparison target with a manuscript label. With `leanexport` and Comparator available, run `python3 -B ../checks/comparator.py` from `lean/` on a trusted local build. The script replays fresh exports with the local Nanoda and Con-Ron kernels.

To typeset from the package root, run `tectonic docs/paper.tex`.

## Source archive

From the package root check the member paths, source bytes and checksum with

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.sha256
```

Running `python3 -B checks/build_archive.py` builds the deterministic archive and checksum from the sources.
