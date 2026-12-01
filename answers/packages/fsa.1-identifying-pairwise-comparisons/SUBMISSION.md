# Palomar submission handoff

**Prepared, not submitted.** Suggested result status and repository label: **Partial**. Lean sources are uncompiled drafts, as requested by the task; kernel acceptance is not implied by package readiness.

The reproducible archive `palomar-submission.zip` contains this complete question directory. Its nested `lean/` is a standalone Lake project, pinned to Lean `v4.37.0-rc1` and immutable Mathlib/transitive dependency revisions. The submission interface is:

- Challenge: `lean/palomar/PairCertificates/Challenge.lean`
- Solution: `lean/palomar/PairCertificates/Solution.lean`
- Comparator configuration: `lean/palomar/PairCertificates/comparator.json`
- Official v0.4 metadata: `lean/palomar/PairCertificates/formalization.yaml`
- Paper: `docs/paper.pdf`
- Paper/source map and verification limitations: `COVERAGE.md`, `VERIFICATION.md`

Both environments import only Mathlib. Their definitions are identical, and all 33 theorem signatures match exactly after namespace renaming. The 33 Challenge proof holes are intentional. Solution is a full proof replay, with no admission, new axiom, native decision shortcut or imported project theorem.

## Reproduce and inspect

From this directory:

```sh
python checks/source_check.py
python checks/package.py --check
sha256sum -c palomar-submission.zip.sha256
```

To regenerate after a source edit:

```sh
python lean/scripts/sync_palomar.py
python checks/source_check.py
python checks/package.py
```

Future compiler verification, **not run in this task**, starts in `lean/` with `lake build`. The optional axiom-audit source is `scripts/Audit.lean`; it prints the 33 Solution dependencies. Run the pinned-compatible Comparator on the provided JSON and NanoDa after successful elaboration. Its permitted foundational axioms are `propext`, `Quot.sound` and `Classical.choice`; this is a permitted set, not a measured audit result.

The archive includes metadata/schema and exact-check evidence. External Palomar authentication, upload, review and acceptance are not performed or claimed. Source authors have not been contacted for endorsement.
