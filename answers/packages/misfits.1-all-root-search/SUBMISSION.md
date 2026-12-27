# Palomar handoff

The project follows `fischer2025-perfect.3-fixing-taxon-extremum`.

| Item | Path |
|---|---|
| Manuscript | `docs/paper.pdf`, `docs/paper.tex` |
| Lean project root | `lean/` |
| Independent Challenge | `lean/palomar/AllRootMisfits/Challenge.lean` |
| Complete Solution | `lean/palomar/AllRootMisfits/Solution.lean` |
| Comparator configuration | `lean/palomar/AllRootMisfits/comparator.json` |
| v0.4 metadata | `lean/palomar/AllRootMisfits/formalization.yaml` |
| Exact paper/target map | `lean/palomar/AllRootMisfits/alignment.json` |
| Axiom-audit module | `lean/scripts/Audit.lean` |
| Source consistency checks | `lean/scripts/sync_package.py --check` |
| Submission archive | `submission.zip` |
| Archive checksum | `submission.sha256` |

There are **22 targets**. The Challenge imports only Mathlib and contains a verbatim independent copy of theorem-free definitions; its proof holes are deliberate. The Solution imports the complete proof library. The pinned toolchain is Lean `v4.37.0-rc1`, and Mathlib is pinned by the accompanying manifest to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Preparation and reproducibility:

```bash
python checks/verify.py
python checks/independent_assignments.py
python lean/scripts/sync_package.py --check
python checks/package_submission.py
```

The archive contains this complete question directory, with the `lean/` subdirectory as the project root. The packaging script records every source member and its SHA-256 hash in `submission-manifest.json`; it excludes its own outputs, transient TeX products, bytecode, and dependency/build caches. Re-running it after edits recreates the archive deterministically.

The pinned build, axiom audit and both Comparator kernels passed locally. See [the verification record](VERIFICATION.md) for reproduction commands and results. The metadata and manuscript record the mathematical scope and automated authorship.
