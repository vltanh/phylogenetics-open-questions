# Standalone Palomar source

The Lean project and dependency lock are under `lean/`.
Palomar v0.4 metadata, Challenge, Solution and Comparator
are under `lean/palomar/MidnightRegister/`. Each of the
twelve statements has an explicit `sorry`. Lean and
Comparator compilation are deferred.

Run `python3 checks/verify.py` for independent finite
verification. In a checkout, `python3 checks/package.py
--check` verifies the archived bytes. The standalone ZIP
has a sibling `SHA256SUMS` file.
