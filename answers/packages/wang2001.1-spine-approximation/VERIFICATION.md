# Verification

From the package root run the commands below. The mathematical checks require Python 3.10 or later. The metadata schema check also uses PyYAML and jsonschema.

```sh
python -B checks/verify.py
python -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
tectonic docs/paper.tex
python3 -B checks/package.py
sha256sum -c palomar-source.zip.sha256
```

[The toolchain](lean/lean-toolchain), [Lake file](lean/lakefile.toml) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and its dependencies. The [metadata checker](checks/catalogue.py) validates target order, synchronization of the [wrappers](checks/sync_palomar.py) and the [schema](checks/palomar-v0.4.schema.json). The [audit](lean/scripts/Audit.lean) imports proof bodies and runs `collectAxioms` over all library and Solution declarations. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. Only the Challenge contains benchmark proof holes.

[The proof reference check](checks/check_routes.py) compares [numbered TeX proofs](docs/paper.tex) to the recorded [reference list](docs/paper_routes.tsv) and the Lean dependencies in `lean/.lake/route_deps.tsv`. The [Comparator driver](checks/comparator.py) requires `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` from the pinned toolchain. It exports Challenge and Solution separately, then checks with Lean, NanoDa and verified Con-Ron.

[The executable checks](checks/verify.py) inspect every constructed network and the serialized selected graph. They test the topological order, parental inheritance and uniqueness of gains, then traverse both state classes at each site. [The small-instance optimum calculation](docs/paper.pdf) records sets of available profiles as a dynamic program over the binary cube. It checks the lower and upper bounds through four sites. An independent enumeration of chains tests the longest-chain search.

The fixtures exercise nested, disjoint and bridged conflicts, private mutations, repeated rows, duplicate and zero columns, and long pairs of incompatible chains. Random column permutations check invariance of the selected cost. Randomly generated histories supply independent upper budgets against which to test the certificates. The generated [results](checks/results.json) can be compared with a fresh run using

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
```

The proof map describes the [formal scope](docs/FORMALIZATION.md). The kernel checks apply to the mathematical results. The executable, running-time analysis and biological model interpretation are checked separately.
