# Standalone Palomar source

The Lean project and dependency lock are in `lean/`.
Palomar v0.4 metadata, Challenge, Solution and Comparator
are under `lean/palomar/BranchHazards/`. Fourteen draft
proof targets have explicit `sorry`. Lean and Comparator
compilation are deferred.

Run `python3 checks/verify.py` for independent verification.
In a checkout, `python3 checks/package.py --check` checks
the archive bytes. The ZIP has a sibling `SHA256SUMS` file.
