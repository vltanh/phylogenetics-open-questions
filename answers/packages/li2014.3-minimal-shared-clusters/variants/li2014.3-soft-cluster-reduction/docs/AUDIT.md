# Reproducing the checks

Use [the pinned toolchain](../lean/lean-toolchain) and [Lake dependencies](../lean/lake-manifest.json). For metadata validation install the Python dependencies in [requirements.txt](../checks/requirements.txt). Run the commands from the package root.

```sh
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
python3 -B checks/verify.py
```

The [generator](../checks/generate_palomar.py) reads [the target table](../checks/target-map.json) and the proof modules. Its `--check` mode compares the generated declarations and Comparator configuration with the tracked files. [Challenge](../lean/palomar/SoftCluster/Challenge.lean) imports definitions and supplies statement placeholders. [Solution](../lean/palomar/SoftCluster/Solution.lean) imports the proof library. The local overlapping-instance linter setting on closure targets retains the public signatures with repeated finite-type arguments.

[Audit.lean](../lean/scripts/Audit.lean) checks the axioms of declarations in every project module and Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit writes `lean/.lake/route_deps.tsv` by following dependencies through intermediate declarations and stopping at mapped results. [check_routes.py](../checks/check_routes.py) compares these dependencies with the references in [the proof text](paper.tex) and [the extracted routes](paper_routes.tsv). The [replay script](../checks/comparator.py) runs the audit and exports the configured targets and toolchain primitives. Comparator checks the statements and replays the solution through Lean, verified Con-Ron and NanoDa.

## Independent calculations

[verify.py](../checks/verify.py) enumerates all families of proper nontrivial input sets through four labels. It compares the worklist with exhaustive stable supersets, tests trace legality and operation budgets, checks quotient transport and compares every legal run with the maximum admissible hierarchy size. It enumerates hierarchies through five labels to compare sibling unions with compatibility.

The tree checks enumerate ordered pairs of full hierarchies through four labels. For each profile, graph reachability is compared with direct closure by intersection of stable supersets. Every legal contraction branch is checked against exhaustive recomputation of minimal sets, including nonminimal contractions. Separate checks reconstruct the quotient trees from the output, verify the chosen child subtrees in every input and evaluate nonnegative weights including zero. Random profiles through nine labels, stars, caterpillars, singletons and invalid inputs exercise the implementation further. The tests are independent of Lean.

## Archive

Build [the manuscript](paper.pdf) with `tectonic -C docs/paper.tex` when the TeX cache is populated. Omit `-C` to allow dependency downloads. The source archive uses fixed entry timestamps and contains paths relative to the package root.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
sha256sum -c MANIFEST.sha256
```

For a fresh build, unpack the archive in a separate directory and run the compilation, Comparator, package and mathematical checks there. The archive and manifest checks use the enclosing package.
