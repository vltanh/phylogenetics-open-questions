# Palomar submission package

The complete question directory contains the manuscript, pinned Lean project, independent Challenge/Solution, v0.4 metadata, exact checks and deterministic archive. The unpublished complete result remains **Claimed**.

The pinned project builds. All **36 original targets** pass both Lean and NanoDa kernels. An enforcing full audit checks **198 declarations** with only `propext`, `Classical.choice` and `Quot.sound`. The shared definition block and original theorem statements are preserved; Challenge retains 36 intentional placeholders. See [verification.md](verification.md) for execution, source scope and the formalization boundary.

From the package root run:

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package.py
python checks/package.py --check
```

From `lean/`, reproduce formal verification in the pinned environment with:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/CherryBounds/comparator.json
```

Comparator must be provisioned. Rebuild `docs/paper.tex`, inspect the PDF and regenerate the archive after changing any source. The archive excludes build caches and transient TeX outputs and includes a SHA-256 source manifest. No external Palomar upload, human endorsement or acceptance is claimed.
