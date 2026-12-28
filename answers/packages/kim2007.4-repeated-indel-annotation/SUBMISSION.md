# Standalone Palomar source

The Lean project and dependency lock are in `lean/`.
The v0.4 Palomar metadata, Challenge, Solution and Comparator
are under `lean/palomar/RepeatedIndel/`. All twelve proof
targets have explicit `sorry`. Lean and Comparator
compilation are deferred.

Run `python3 checks/verify.py` for independent verification.
In a checkout, `python3 checks/package.py --check` verifies
the archived bytes. The ZIP has a sibling `SHA256SUMS` file.
