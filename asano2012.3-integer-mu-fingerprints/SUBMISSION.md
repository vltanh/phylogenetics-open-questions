# Palomar submission package

The directory follows the requested reference layout and contains the complete manuscript, substantive proof sources, independent statement challenge, solution, comparator configuration, metadata, audit, implementation and checks. `submission.zip` is a standalone copy of those files under the directory name `asano2012.3-integer-mu-fingerprints`.

**Submission status:** prepared for upload and further checking; not submitted or accepted. The Lean sources have been mathematically/source reviewed but **have not been compiled or kernel checked**. Comparator and NanoDa have not run. The metadata explicitly records this status.

## Entry points

| Item | Path |
| --- | --- |
| Manuscript | `docs/paper.pdf` |
| Lean project root | `lean/` |
| Concrete definitions | `lean/MuFingerprint/Defs.lean` |
| Integer main proof | `lean/MuFingerprint/Main.lean` |
| Modular main proof | `lean/MuFingerprint/Modular.lean` |
| Explicit prime supply | `lean/MuFingerprint/PrimeSupply.lean` |
| Independent Challenge | `lean/palomar/MuFingerprint/Challenge.lean` |
| Solution | `lean/palomar/MuFingerprint/Solution.lean` |
| Comparator configuration | `lean/palomar/MuFingerprint/comparator.json` |
| Formalization metadata | `lean/palomar/MuFingerprint/formalization.yaml` |
| Pending axiom/dependency audit | `lean/scripts/Audit.lean` |
| Review and theorem correspondence | `docs/VERIFICATION.md` |

The Comparator is configured for 40 theorem targets and permits only `propext`, `Quot.sound` and `Classical.choice`. Its `enable_nanoda` field is true. This is the intended audit policy, not a report that those tools have accepted the proofs. The Challenge's deliberate statement holes are excluded from the proof-development admission count.

## Checks that do not compile Lean

From the extracted package root:

```sh
python checks/verify.py
python checks/modular_verify.py
python lean/scripts/sync_palomar.py
python checks/package_check.py
sha256sum -c SHA256SUMS
```

`package_check.py --schema /path/to/v0.4.schema.json` also validates the metadata against the official v0.4 schema when jsonschema is installed. The schema URL is recorded in the metadata. The shipped checks do not download dependencies or compile Lean.

## Later kernel-checking stage

The following commands are provided for a future checking stage; they were deliberately **not executed** for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Run the current official Comparator with `palomar/MuFingerprint/comparator.json` from the Lean project root, using its documented command-line interface. This package does not invent or pin an unverified external Comparator invocation. Resolve any elaboration issues before claiming kernel verification or submitting as a completed formalization.

## Reproduce the archive

```sh
python checks/package_check.py --write
python checks/package_check.py
```

The archive uses fixed timestamps and sorted members. `SHA256SUMS` covers every payload file plus `submission.zip`; it excludes itself. The archive excludes generated TeX intermediates, Python bytecode, Lean caches, itself and the outer hash manifest. The outer manifest stays beside the archive. Source changes require regenerating both.
