# Palomar source snapshot

The [standalone archive](submission/palomar-submission.tar.gz) contains
the paper, exact Python checks and pinned Lean project. The Challenge and
Solution share eight unfinished theorem proofs. Lean and Comparator
compilation were deferred.

- Lean `leanprover/lean4:v4.37.0-rc1`
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- [Palomar metadata](lean/palomar/CachedRatchet/formalization.yaml)
- [Comparator configuration](lean/palomar/CachedRatchet/comparator.json)
- [SHA-256](submission/SHA256SUMS)

Run `python3 checks/package_submission.py` to regenerate and byte-check the archive.
