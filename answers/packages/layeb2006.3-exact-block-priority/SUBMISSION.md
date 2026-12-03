# Palomar source snapshot

The standalone [source archive](submission/palomar-submission.tar.gz) contains
the draft, the Python checks, and a pinned Lean project. The model records
the pair paths, nested anchor chains, both score conventions, and their
bound. The Challenge and Solution share eight unfinished proof statements.

- Lean `leanprover/lean4:v4.37.0-rc1`
- Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- [Palomar metadata](lean/palomar/BlockPriority/formalization.yaml)
- [Comparator configuration](lean/palomar/BlockPriority/comparator.json)
- [SHA-256](submission/SHA256SUMS)

Rebuild and verify the archive with `python3 checks/package_submission.py`.
Lean and Comparator compilation were deferred. No registry upload was made.
