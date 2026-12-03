# Standalone Palomar source

The Lean project and dependency lock are under `lean/`.
Palomar v0.4 metadata, Challenge, Solution and Comparator
are under `lean/palomar/CoffeeReplication/`.
All twelve proof targets have explicit `sorry`. Lean and
Comparator compilation are deferred.

Run `python3 checks/verify.py` for the independent finite
verification. In the repository, `python3 checks/package.py --check`
checks the archived bytes. The standalone ZIP has a sibling
`SHA256SUMS` file.
