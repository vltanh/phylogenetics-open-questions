# Local archive replay

Verify `submission.zip` with `sha256sum -c submission.zip.sha256`, then extract it to an independent directory. From that directory, run `python -B checks/verify.py` and `python -B checks/independent.py`.

From the extracted `lean/` directory, run `lake build` and `lake env lean scripts/Audit.lean`. The project pins Lean and Mathlib through its [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). Comparator reads [comparator.json](lean/palomar/AlternativePenalties/comparator.json). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [statement map](docs/FORMALIZATION.md) identifies the scope of the [Palomar metadata](lean/palomar/AlternativePenalties/formalization.yaml).
