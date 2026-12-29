# Local verification

Use the [pinned Lean toolchain](lean/lean-toolchain), [Lake dependencies](lean/lake-manifest.json) and Python 3.11 or later with [the schema dependencies](checks/requirements.txt). Run from the package directory.

```sh
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
python3 -B checks/check_routes.py
python3 -B checks/verify.py
python3 -B code/identify.py --choices examples/nonjoint-membership.json
```

The [Challenge](lean/palomar/Regularization/Challenge.lean) imports shared definitions and contains statement placeholders. The [Solution](lean/palomar/Regularization/Solution.lean) invokes the library proofs. The [driver](checks/comparator.py) runs the [audit](lean/scripts/Audit.lean) and compares fresh exports in Lean, verified Con-Ron and NanoDa using the [target configuration](lean/palomar/Regularization/comparator.json). The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The route check reads `lean/.lake/route_deps.tsv` from the audit. Package checks validate the [metadata](lean/palomar/Regularization/formalization.yaml), exported statements and [proof map](docs/theorem-map.tsv).

The [graph tests](checks/verify.py) group closed tables by sparse observation, compare supports and row membership possibilities, and extract the full relation and clusters from explicit DAGs. They exercise Hasse arcs, rooted witnesses, inconsistent observations and [individual leaf changes](examples/nonjoint-membership.json). Run with assertions enabled. Typeset a separate copy using `tectonic docs/paper.tex`.

The catalogue copy includes the [source archive](palomar-source.zip). Verify the outer checksums and archive contents there.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-source.zip.sha256
python3 -B checks/build_archive.py --check
```

For a clean replay unpack the archive under `hellmuth2026.5-reg2-uniqueness` and run the local commands there. The archive omits generated Lake files, the outer manifest and its own checksum.
