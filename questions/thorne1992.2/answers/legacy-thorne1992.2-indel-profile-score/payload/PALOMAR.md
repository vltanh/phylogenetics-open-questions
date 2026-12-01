# Palomar handoff

**Status: Partial; prepared proof draft; not submitted.**

The directory follows the reference `fischer2025-perfect.3-fixing-taxon-extremum`
layout. `submission.zip` contains the manuscript, independent formal challenge,
proof-replay solution, official v0.4 metadata, pinned Lean project, executable
checks, source audit, license and source manifest. `submission.json` is a local
handoff index, not a replacement for the official metadata schema.

## Entry points

| Item | Path |
| --- | --- |
| Draft paper | `docs/paper.pdf` |
| Official metadata | `formalization.yaml` |
| Metadata beside formal sources | `lean/palomar/IndelProfile/formalization.yaml` (identical copy) |
| Challenge module | `IndelProfile.Challenge` |
| Solution module | `IndelProfile.Solution` |
| Formal source root | `lean/palomar` |
| Comparator configuration | `lean/palomar/IndelProfile/comparator.json` |
| Full proof library | `lean/IndelProfile/Main.lean` |
| Axiom-audit commands | `lean/scripts/Audit.lean` |
| Build configuration | `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` |

There are 21 challenge targets in namespace `IndelProfileChallenge`. Each
Challenge target is an intentional hole. The Solution independently repeats the
same definitions and complete proof sources, importing only Mathlib; it does not
import the proved project library as an oracle. The permitted standard axioms in
the Comparator configuration are `propext`, `Quot.sound`, and `Classical.choice`.
There are no declared custom axioms and no admissions in the Solution or library.
An executed axiom inventory remains pending because Lean was not run.

## Preparation checks

From the question directory:

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/package.py --check
```

The archive is deterministic under the supplied Python packager. Its source
manifest hashes every payload file except the manifest itself. The archive also
contains that manifest. `submission.sha256` hashes the complete archive; the
archive and its checksum are excluded from the payload to avoid self-reference.

If the manuscript or any source changes, regenerate and check with:

```sh
python lean/scripts/sync_palomar.py
python checks/package.py
python checks/package.py --check
```

Keep the root and formal-source metadata copies identical when editing metadata.
Regenerate `docs/paper.pdf` after editing its TeX source. Python requirements are
listed in `checks/requirements.txt`.

## Later execution

The supplied Lake project supports the usual build and axiom-review commands,
from `lean`:

```sh
lake build
lake env lean scripts/Audit.lean
```

These commands have not been executed. After a successful build, the included
Comparator configuration is the handoff to the installed Palomar/Comparator
runner. Its `enable_nanoda: true` requests independent checking; it does not
record a successful run. No Palomar account action or external submission was
performed. The package is ready for review and submission as an explicitly
uncompiled draft, with the original problem marked Partial.
