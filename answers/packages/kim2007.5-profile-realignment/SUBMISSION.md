# Standalone Palomar source

The Lean project and dependency lock are in `lean/`.
The v0.4 Palomar metadata, Challenge, Solution and Comparator
are under `lean/palomar/IndelignMerge/`. Each of the
twelve proof targets has an explicit `sorry`. Lean and
Comparator compilation are deferred.

Run `python3 checks/verify.py` for independent checks. In a
checkout, `python3 checks/package.py --check` verifies
the archive bytes. A SHA-256 checksum is included.
