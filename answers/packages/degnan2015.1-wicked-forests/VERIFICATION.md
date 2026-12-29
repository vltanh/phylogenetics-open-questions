# Verification

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and Mathlib. Use Python 3.11 or later, PyYAML and jsonschema for the metadata check, and a C++20 compiler for the independent coverage test. The mathematical Python checks use only the standard library. Run the commands from the package root with Python assertions enabled.

## Source integrity

On the catalogue copy, verify the [source archive](palomar-source.zip) and its checksum before rebuilding the paper.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.sha256
python3 -B checks/build_archive.py --check
```

The archive contains the sources, manuscript, metadata and reproduction scripts. The manifest and the archive's own checksum sit outside it.

## Proofs and independent calculations

The following commands work in the package or in an extracted archive.

```sh
python3 -B checks/check_package.py
(
  cd lean &&
  lake build &&
  lake env lean -DwarningAsError=true scripts/Check.lean &&
  lake env lean -DwarningAsError=true scripts/Audit.lean &&
  lake env lean -DwarningAsError=true scripts/Runtime.lean
)
python3 -B checks/check_routes.py
python3 -B checks/test_certificates.py
python3 -B checks/test_recovery.py
python3 -B verify.py
python3 -B checks/verify_eight.py
python3 -B checks/comparator.py
```

The kernel checks use large exact integers. Allow several minutes for a clean build and for the external kernels. The [FullEight executable](lean/scripts/FullEight.lean) builds separately through the coverage checker. Use `CXX=clang++` or another C++20 compiler if the default `c++` does not support the required standard.

## Proof interfaces

The [Challenge](lean/palomar/WickedForests/Challenge.lean) imports only Std and Mathlib and contains the definitions and target statements. The placeholder proofs belong to this comparison interface. The [Solution](lean/palomar/WickedForests/Solution.lean) derives the same statements from the library. The [synchronization script](checks/sync_palomar.py) derives the shared declarations from [Defs](lean/WickedForests/Defs.lean), generates the separate signature check and checks the audit imports. Use `python3 -B checks/sync_palomar.py --check` for a read-only comparison.

The [audit](lean/scripts/Audit.lean) visits declarations from the proof modules and Solution, requiring their axioms to lie in `propext`, `Classical.choice` and `Quot.sound`. It writes `lean/.lake/route_deps.tsv`. The [route checker](checks/check_routes.py) compares these dependencies to the manuscript with the documented [scope distinctions](docs/route_scope.tsv).

The [Comparator configuration](lean/palomar/WickedForests/comparator.json) lists the exact targets. The [driver](checks/comparator.py) makes fresh exports in the local build directory and invokes verified Con-Ron, NanoDa and the default Lean kernel. The [metadata](lean/palomar/WickedForests/formalization.yaml) and [proof map](docs/FORMALIZATION.md) specify the extent of these claims.

## Finite evidence

- The kernel certificates recalculate the graph and orientation masks, evaluate the finite search predicates, verify the rational witnesses by integer arithmetic and verify the weighted eight-leaf inequalities.
- [Runtime](lean/scripts/Runtime.lean) exercises an independent implementation based on ordered pair choices. [verify.py](verify.py) checks the finite rooted extrema on six and seven leaves, the paired eight-leaf class, the mixed witness, and rooted and unrooted transfer tests through seven leaves. At seven leaves it checks that the mutual single-rival graph has clique number nine.
- The [certificate tests](checks/test_certificates.py) read the LaTeX tables and the Lean data. They compare clade masks and branch parameters and check the weighted inequalities by filtering the independent history enumeration to relevant clades.
- The [coverage checker](checks/verify_eight.py) runs the compiled Lean and [C++](checks/full_eight.cpp) searches, compares their complete shape tables with each other and the paper, and fails on any family with no verified obstruction. C++ recomputes every history column by listing linear extensions and comparing them to the population profiles, independently of the recursion that enumerates pair choices. This exhaustive coverage check is a separate computer-assisted argument.
- The [recovery tests](checks/test_recovery.py) exercise odd and even combs, the exchangeable bottom slots, unresolved comparisons, invalid trees and the JSON interface.

Use `tectonic docs/paper.tex` to render the manuscript and `python3 -B checks/build_archive.py` to regenerate the source archive.
