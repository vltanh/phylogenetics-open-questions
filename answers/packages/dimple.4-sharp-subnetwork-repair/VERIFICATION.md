# Verification

## Executable checks

Use Python 3.10 or later from the package root. These checks use the standard library.

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/mergers.py | diff -u checks/mergers.json -
python3 -B checks/dags.py | diff -u checks/dags.json -
```

[Gall trials](checks/verify.py) compare the minimum profile distance and weighted ambiguity budget against enumeration, construct mixed observations, check projection and exercise a local majority guarantee beyond the uniform bound.

[Merger trials](checks/mergers.py) enumerate legal observations, erased sets and feasible unchanged subsets in finite fixtures. They compare optimum candidate sets with the direct merger and compute the first failure cost by trying every truth. Cases include zero weights, forced records, unavailable event evidence, conflicting assignments and tied candidates. The attack returned by the threshold routine must attain the enumerated cost.

[Graph trials](checks/dags.py) construct binary DAGs and take path unions from the lowest stable ancestor with series suppression and parallel merging. The canonical graph key exhausts permutations within tied invariant classes. The checks compare its equality relation with arm signatures and marker, order and rooted predicates, including every nonempty nested selection on the specified gall fixture. They compare weighted trinet votes against the exact merger and test event survival on joined galls.

## Lean

Use the toolchain and mathlib revision pinned in [lean](lean). The metadata check uses PyYAML.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

The [Challenge](lean/palomar/SubnetworkRepair/Challenge.lean) has intentional placeholder proofs for independent comparison. [Solution](lean/palomar/SubnetworkRepair/Solution.lean) applies the kernel-checked library. The [audit](lean/scripts/Audit.lean) visits all library and Solution declarations, including private declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [proof map](docs/FORMALIZATION.md) and [paper dependencies](docs/paper_routes.tsv) describe the correspondence to the manuscript.

The synchronization check compares the module list with the audit, checks the statement interfaces and checks the declared comparison order. The metadata check compares the source alignment with the [Comparator configuration](lean/palomar/SubnetworkRepair/comparator.json). With local `leanexport` and Comparator commands available, replay on a trusted build from `lean/` using `python3 -B ../checks/comparator.py`. The replay uses fresh exports and local Nanoda and Con-Ron kernels.

## Source archive

Run from the package root. The member check compares paths and bytes and checks the digest.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.sha256
```

To build the deterministic archive and its checksum from source, run `python3 -B checks/build_archive.py`.
