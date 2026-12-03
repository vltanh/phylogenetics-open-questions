# Standalone Palomar source

The project and dependency lock are under `lean/`. The v0.4 source
metadata, challenge, solution and Comparator configuration are in
`lean/palomar/QuasiShadows/`. Every solution proof has an explicit
`sorry`, with no intended added axioms.

Run `python3 checks/verify.py` to replay the finite checks. Run
`python3 checks/package.py --check` in the repository to check
the archive byte-for-byte against the source. The standalone ZIP
has a sibling `SHA256SUMS` file. Lean and Comparator compilation
are deferred.
