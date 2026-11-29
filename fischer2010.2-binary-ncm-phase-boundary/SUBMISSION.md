# Palomar submission package

This question directory follows the reference layout. The submission root for Lean is `lean/`; the accompanying manuscript is `docs/paper.pdf` with source `docs/paper.tex`.

- Toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Challenge: `palomar/BinaryPhase/Challenge.lean`, importing only Mathlib.
- Solution: `palomar/BinaryPhase/Solution.lean`, importing the proof library.
- Comparison policy: `palomar/BinaryPhase/comparator.json`.
- Metadata: `palomar/BinaryPhase/formalization.yaml`, official v0.4 schema.
- Future axiom audit: `scripts/Audit.lean`.

Every Challenge target has the identical source-level signature in the Solution and its proof module. Shared definitions are copied verbatim and checked. Only designated Challenge theorem bodies contain `sorry`.

**Prepared for submission; not submitted and not kernel verified.** Per the requested workflow, no compilation has been run. Before treating this as an accepted formal result, elaborate the pinned project, check the axiom audit, and run Palomar's Comparator and NanoDa replay. The permitted standard-axiom list is a policy, not a report of observed dependencies.

Source-only validation:

```bash
python3 scripts/sync_challenge_defs.py --check
python3 scripts/check_package.py
```

The metadata and manuscript accurately mark the result as an uncompiled draft and limit the formal statement to binary topologies.
