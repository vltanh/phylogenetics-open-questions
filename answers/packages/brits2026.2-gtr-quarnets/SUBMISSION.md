# Local verification package for brits2026.2

The [paper](docs/paper.pdf) proves pointwise identification in the stationary level-one model with strict commuting edges, including common-generator GTR, and gives a level-two counterexample for unrestricted topology identification. The [proof map](docs/FORMALIZATION.md) separates the checked incidence theorem from the graph-pruning and finite spectral arguments.

Use the Lean project in [lean](lean) with the [comparison configuration](lean/palomar/GTRQuarnets/comparator.json), [formalization metadata](lean/palomar/GTRQuarnets/formalization.yaml), [Challenge](lean/palomar/GTRQuarnets/Challenge.lean) and [Solution](lean/palomar/GTRQuarnets/Solution.lean). The [verification guide](docs/VERIFICATION.md) explains local exports and replay.

The source tarball preserves the package layout under `GTRQuarnets/`. Its Lean root is `GTRQuarnets/lean/`. The complete ZIP includes the source tarball and a checksum manifest. Run `python3 -B checks/build_submission.py --check` from the package root to verify existing archives.
