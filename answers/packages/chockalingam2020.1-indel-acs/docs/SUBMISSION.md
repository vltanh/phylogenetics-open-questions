# Local verification and archive

Use an immutable commit of `vltanh/phylogenetics-open-questions`. The project root is `answers/packages/chockalingam2020.1-indel-acs/lean`. The archive contains the package directory.

| Setting | Value |
|---|---|
| Challenge | `IndelACS.Challenge` |
| Solution | `IndelACS.Solution` |
| Comparator configuration | `palomar/IndelACS/comparator.json` |
| Metadata | `palomar/IndelACS/formalization.yaml` |

The library and Solution build with Lean and Mathlib pinned to `v4.37.0-rc1`. The axiom audit permits only `propext`, `Quot.sound` and `Classical.choice`. The Challenge imports Mathlib and contains the deliberate proof placeholders. The Solution imports the proof library independently.

Start in the package directory.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
lake env lean scripts/Audit.lean
```

The first audit rejects unexpected dependencies throughout the library and Solution. The second lists the axioms of the registered implementation theorems.

Comparator and NanoDa require separate execution with their sandbox prerequisites. From `lean/`, run the following command.

```sh
lake env lake comparator --config=palomar/IndelACS/comparator.json
```

From the package directory, `python3 checks/package_submission.py` creates `submission/palomar-submission.tar.gz` and its SHA-256 checksum. This is a local archive. The catalogue question remains partial.
