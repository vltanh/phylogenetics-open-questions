# Reproduce the checks

Use the [pinned Lean toolchain](lean/lean-toolchain) and the Mathlib commit
in [lake-manifest.json](lean/lake-manifest.json). Comparator must be on
the executable search path. Run from the package root.

```sh
python3 -B lean/scripts/sync_palomar.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
python3 -B checks/verify.py
```

The [contract](lean/palomar/MdcKernel/Challenge.lean) lists the proof
obligations. The [solution](lean/palomar/MdcKernel/Solution.lean)
contains the proofs. The [comparator](lean/palomar/MdcKernel/comparator.json)
requires the Lean kernel, NanoDa and verified Con-Ron. The axiom check
permits propositional extensionality, classical choice and quotient soundness.

To produce the archive and compare its content to the source, run

```sh
python3 -B checks/package_submission.py
python3 -B checks/package_submission.py --check
sha256sum -c submission.zip.sha256
```
