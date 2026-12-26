# Palomar submission package

Status: **Partial research result; source-reviewed, uncompiled Lean draft**.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: draft in `docs/`, Lean project in `lean/`, independent statements and separate proof solution in `lean/palomar/TropicalKernels/`, and exact checks in `checks/`.

## Archive

`palomar-submission.zip` contains the complete directory sources, paper PDF, offline v0.4 schema, pinned Lean/Mathlib project, Challenge, Solution, Comparator configuration, formalization metadata, source audit, mathematical checks and literature/repository audits. It excludes itself and `SHA256SUMS`, plus generated cache files. The deterministic member manifest is `ARTIFACTS.sha256`; `SHA256SUMS` additionally records the archive digest. Rebuild with `python checks/package.py`; verify with `python checks/package.py --check`.

## Formal files

- Challenge: `lean/palomar/TropicalKernels/Challenge.lean` (42 intentional placeholders).
- Solution: `lean/palomar/TropicalKernels/Solution.lean` (42 proofs applying the reviewed library).
- Comparator: `lean/palomar/TropicalKernels/comparator.json`.
- Metadata: `lean/palomar/TropicalKernels/formalization.yaml`, validated against the included schema.
- Toolchain: `leanprover/lean4:v4.37.0-rc1`; Mathlib pinned by tag and manifest commit.

After extraction, the project can be compiled by a reviewer from `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The axiom audit inspects all library declarations and the Solution; the configured permitted axioms are only `propext`, `Classical.choice` and `Quot.sound`. The Comparator configuration enables NanoDa. These are **provided future review steps**, not completed verification. No runtime axiom dependency list or Lean-kernel certificate is claimed.

## Completed checks

```sh
python checks/verify.py
python checks/independent_verify.py
python checks/cube_verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package.py --check
```

The package is prepared for submission; it has not been submitted to Palomar. External theorem boundaries and source review limits are documented in `FORMALIZATION_REVIEW.md`. The research question remains Partial, and statements already answered in the literature are credited in `LITERATURE_AUDIT.md` and the manuscript.
