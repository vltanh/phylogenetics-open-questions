# Standalone Palomar source

The project and dependency lock are under `lean/`. The Palomar
v0.4 metadata, challenge, solution and Comparator configuration
are in `lean/palomar/PrimeCertificates/`. All eight solution
proofs have explicit `sorry`. Lean and Comparator compilation
are deferred.

Run `python3 checks/verify.py` to replay the finite checks.
In the repository, `python3 checks/package.py --check` compares
the source archive byte-for-byte. The standalone ZIP has a
sibling `SHA256SUMS` file.
