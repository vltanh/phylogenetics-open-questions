# Palomar submission handoff

**Prepared for submission validation; not submitted.** Overall question status is **Partial**. The finite theorems are proof drafts with no proof holes outside the intentional Challenge placeholders.

- Lean project: `lean/`
- Toolchain: Lean `v4.37.0-rc1`
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- Challenge module: `PsarWeights.Challenge`
- Solution module: `PsarWeights.Solution`
- Metadata: `lean/palomar/PsarWeights/formalization.yaml`
- Comparator config: `lean/palomar/PsarWeights/comparator.json`
- Axiom-audit source: `lean/scripts/Audit.lean`
- Submission archive: `submission.zip`
- Payload hashes: `submission.manifest.json`

The Challenge is standalone and imports only Mathlib. The Solution independently repeats all definitions and proof source rather than importing the completed proof library. All fifteen target headers match the paper-to-Lean map. `lean/scripts/sync_palomar.py` regenerates these files from the library.

## Pending validation

From `lean/`, obtain the pinned dependencies and run `lake build`; then execute the axiom audit and the standard Comparator/NanoDa workflow using the supplied config. These were deliberately not executed in this session because the requested deliverable is a source-reviewed Lean draft without required compilation.

Permitted standard axioms are `propext`, `Quot.sound`, and `Classical.choice`. No additional axiom declarations occur in the library or Solution. Their executed transitive dependency inventory remains pending.

Run `python checks/package.py` from the question directory to rebuild the deterministic archive. The generated manifest lists SHA-256 hashes of every archived payload member. The archive and manifest are derived artifacts and are excluded from their own payload list.
