# Palomar review package: `billera2001.3`

**Overall research status:** Partial. **Formal status:** 22 draft Lean targets, uncompiled, source-replayed. **External submission:** not made.

The directory follows the prior project pattern `fischer2025-perfect.3-fixing-taxon-extremum`. A deterministic archive `submission.zip` carries the six-page paper/PDF, its TeX source, the exact inference implementation, exact finite tests, prior-work audit, a theorem-to-source map, a pinned Lean/Mathlib project, independent Challenge and full Solution, Comparator metadata and an axiom-inspection script.

- Toolchain `leanprover/lean4:v4.37.0-rc1`.
- Pinned Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` with transitive pins in `lake-manifest.json`.
- Official v0.4 schema URL in `lean/palomar/BHVConfidence/formalization.yaml`.
- `lean/palomar/BHVConfidence/comparator.json` lists the 22 exact theorem targets and NanoDa configuration.
- `submission.zip.sha256` is the deterministic archive checksum and `MANIFEST.sha256` lists every payload file.

## Checks performed

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package_check.py
```

The tests check graph recognition independently, exact margin/coverage algebra on finite discrete samples, adversarial invalid inputs, and geometric/rational examples. The paper PDF was built in two pdflatex passes and all six pages were rendered and inspected. Package validation checks literal source synchronization, source holes, pins, metadata structure and manifest/archive identity. None of these commands runs the Lean compiler.

## Formal gates pending

```sh
cd lean
lake update          # preserve pinned revisions and audit any manifest changes
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# Then run the Palomar Comparator/NanoDa workflow on
# palomar/BHVConfidence/comparator.json with the independent Solution.
```

**These commands are instructions, not a record of successful execution.** The ordinary implementation and Solution contain no intentional proof holes or added axioms. The Challenge has exactly 22 intentional placeholders. Concrete BHV geometry and random-tree probability construction are documented formal boundaries in `PROOF_MAP.md`, and the external concentration inequalities are cited background.

Both human specialist review and publication-priority confirmation remain outstanding; no kernel-level theorem verification or external Palomar acceptance is claimed.
