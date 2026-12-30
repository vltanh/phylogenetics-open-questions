# Local verification

Run these commands in the package directory with Python 3.11 or later
and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
python3 -B checks/static_package.py
python3 -B checks/verify.py
python3 -B checks/sampling.py
(cd lean && lake build)
python3 -B checks/comparator.py
```

[Challenge](lean/palomar/NonbinaryQDC/Challenge.lean) imports Mathlib
and shares the definitions in the proof library. The
[solution](lean/palomar/NonbinaryQDC/Solution.lean) imports the proofs.
The [comparator configuration](lean/palomar/NonbinaryQDC/comparator.json)
and [metadata](lean/palomar/NonbinaryQDC/formalization.yaml) identify
the targets. The project audit checks transitive axioms before comparing
the exports with Lean, NanoDa and verified Con-Ron.

Use `sha256sum -c submission.sha256` to check the archive and
`python3 -B checks/package.py` to rebuild it in a directory with the
package name. The source hashes are in [manifest.json](manifest.json).
