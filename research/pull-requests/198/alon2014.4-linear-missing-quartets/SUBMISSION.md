# Palomar submission handoff

Prepared source package for question `alon2014.4`; **not submitted**.
Lean proofs are source-reviewed, complete drafts and deliberately **uncompiled**.

## Exact source and paths

`PALOMAR.json` beside the archive records the public GitHub repository, full
40-character scoped commit, selected project, Comparator path and metadata path.
Use that immutable commit, not a moving branch name. It contains only this
question package and its license. The research PR retains one question directory
and its catalogue entries.

| Field | Value within the scoped snapshot |
|---|---|
| Selected project | `lean` |
| Comparator | `lean/palomar/LinearQuartets/comparator.json` |
| Metadata | `lean/palomar/LinearQuartets/formalization.yaml` |
| Challenge module | `LinearQuartets.Challenge` |
| Solution module | `LinearQuartets.Solution` |
| Targets | 20 |
| Manuscript | `docs/paper.pdf` |
| License | `LICENSE` (Apache-2.0) |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The [current Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
checks every Lean source in the submitted repository, including unused projects.
The isolated snapshot avoids including unrelated catalogue developments. All its
Lean sources have module headers and respect the line limits; the Challenge
respects its stricter line and byte limits.

## Reproduce completed checks

Run from the question directory (or the root of an extracted source archive):

```sh
python checks/verify.py
python checks/verify_witness.py
python lean/scripts/source_audit.py
python checks/check_submission.py
python checks/package_submission.py --check
```

The metadata check requires Python 3.11+, PyYAML and jsonschema. It uses the
included, unchanged upstream v0.4 schema and checks Palomar's additional source
provenance constraints. Independent mathematical/executable checks and their
limits are recorded in `REVIEW.md` and `checks/verification.json`.

To rebuild the deterministic archive after a deliberate source change:

```sh
python checks/package_submission.py
```

`palomar-submission.zip` contains the complete payload plus `PAYLOAD.sha256`.
The archive hash is in `palomar-submission.zip.sha256`. The Git coordinates in
`PALOMAR.json` are external to the payload, avoiding a self-referential commit
or checksum. A source change requires a new scoped commit and updated coordinates.

## Formal boundary and remaining validation

The new general free-witness completion argument, clean-chart coherence, anchored-six and single-hole finite certificates, forced-fill correctness, strict class inclusion, counterexample and quadratic design are formal targets. There are 20 matching targets across 47 Lean files. The classical equivalence between complete quartet tables with valid five-restrictions and binary graph trees is an explicit literature dependency. Newick reconstruction, Python extraction and machine-operation counting are implementation/prose consequences, not a formal machine-cost model.

Proof admissions occur only in the intentionally incomplete Challenge. The
Solution imports the proof library, not the Challenge. The permitted standard
axioms are `propext`, `Quot.sound`, and `Classical.choice`; this is an intended
allowlist, not the output of an executed kernel dependency audit.

Before actual registration, Lean and the trusted Comparator/NanoDa verifier must
accept the package. These commands are prepared as a handoff, **not recorded as
successful runs**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Run the trusted Comparator using the exact configuration above. Any elaboration
repair changes the source commit and must be followed by a new source snapshot
and comparison. No compilation, Comparator/NanoDa success, Palomar submission,
acceptance, human expert review or original-author endorsement is claimed.

## Production account

The-Anh Vu-Le directed the research. ChatGPT agents produced the mathematical,
Lean, software and manuscript drafts and carried out distinct cross-reviews.
The human name in the metadata records responsibility under Palomar's required
human-authorship convention; it does not assert a completed human proof review.
