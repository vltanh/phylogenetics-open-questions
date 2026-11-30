# Palomar submission package

The complete self-contained source package is `submission/holder2011.2-unrealizable-map-palomar.zip`. It follows the requested reference layout and includes the paper, all source proofs, metadata, independent Challenge and Solution, exact checks and the Apache-2.0 license.

| Component | Path inside the extracted directory |
|---|---|
| Manuscript | `docs/paper.pdf` |
| Lean project | `lean/` |
| Challenge | `lean/palomar/HolderMAP/Challenge.lean` |
| Solution | `lean/palomar/HolderMAP/Solution.lean` |
| Comparator configuration | `lean/palomar/HolderMAP/comparator.json` |
| Metadata, schema version v0.4 | `lean/palomar/HolderMAP/formalization.yaml` |
| Axiom-printing script | `lean/scripts/Audit.lean` |
| Statement and definition synchronization | `lean/scripts/sync_palomar.py` |
| Exact verification results | `checks/verification.json` |
| Source audit results | `checks/source_audit.json` |

There are 27 selected target statements. The Challenge has exactly one deliberate hole per target and complete definitions. The Solution has the same target names and types, all proof bodies and no admissions. Both import only Mathlib; the Solution does not import the Challenge. Namespace: `HolderMAPChallenge`.

The manifest pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. This is the reference layout's toolchain. The Comparator configuration permits only `propext`, `Quot.sound`, and `Classical.choice`, and requests NanoDa verification.

## Current state

Source review, exact independent checks, paper/statement correspondence and archive checks have been completed. **Lean compilation, kernel verification, Comparator, NanoDa and external submission remain pending.** The archive is prepared for submission review and the next verification stage; it is not a record of acceptance.

## Commands for the next verification stage

These commands are documented, not reported as executed:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Run a current, independently installed `leanprover/comparator` against `palomar/HolderMAP/comparator.json` according to that tool's interface. The configuration selects the two environments and requests NanoDa. Inspect the resulting compilation, axiom and comparison reports before representing the project as kernel verified or submitting it as such.

To regenerate the source-only submission after any edits:

```sh
python3 lean/scripts/sync_palomar.py
python3 checks/verify.py
python3 checks/source_audit.py
python3 checks/package.py
```

The archive is deterministic: sorted entries, fixed ZIP timestamps, SHA-256 contents manifest. `submission/MANIFEST.sha256` records all included source files; the manifest itself is also included inside the ZIP. `submission/archive.sha256` identifies the completed ZIP. Paper build intermediates, compiler outputs, cached dependencies and the archive itself are excluded from its contents.
