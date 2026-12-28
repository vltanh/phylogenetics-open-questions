# Verification

## Executable checks

Use Python 3.10 or later from the package root. These checks use the standard library.

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/networks.py | diff -u checks/networks.json -
```

[Gall tests](checks/verify.py) score displayed trees by explicit ancestor paths and check the subset optimum, the likelihood obstruction and the one-sided finite bounds.

[Network tests](checks/networks.py) enumerate independent lineage choices and compare their conditional probabilities to the recursion for small networks. The checks include the hybrid cherry, inheritance perturbations, a switching constraint, polynomial sign comparisons and unrestricted inheritance on galls.

## Lean

Use the toolchain and mathlib revision pinned in [lean](lean). The metadata check uses PyYAML.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

The [Challenge](lean/palomar/JointGall/Challenge.lean) has intentional placeholder proofs for independent comparison. [Solution](lean/palomar/JointGall/Solution.lean) applies the kernel-checked library. The [audit](lean/scripts/Audit.lean) visits all library and Solution declarations, including private declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [proof map](docs/FORMALIZATION.md) and [paper dependencies](docs/paper_routes.tsv) describe the correspondence to the manuscript.

The synchronization check compares the module list with the audit, checks the statement interfaces and checks the declared comparison order. The metadata check compares the source alignment with the [Comparator configuration](lean/palomar/JointGall/comparator.json). With local `leanexport` and Comparator commands available, replay on a trusted build from `lean/` using `python3 -B ../checks/comparator.py`. The replay uses fresh exports and local Nanoda and Con-Ron kernels.

## Source archive

Run from the package root. The member check compares paths and bytes and checks the digest.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.sha256
```

To build the deterministic archive and its checksum from source, run `python3 -B checks/build_archive.py`.
