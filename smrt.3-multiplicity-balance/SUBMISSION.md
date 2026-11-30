# Palomar handoff

This is a complete **uncompiled research submission package** for the
weighting and computation component of `smrt.3`. It has not been submitted
to Palomar or accepted by any review process.

- Project: `smrt.3-multiplicity-balance/lean`
- Challenge: `palomar/MultiplicityBalance/Challenge.lean`
- Solution: `palomar/MultiplicityBalance/Solution.lean`
- Configuration: `palomar/MultiplicityBalance/comparator.json`
- Metadata: `palomar/MultiplicityBalance/formalization.yaml`
- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The independent Challenge imports only Mathlib, reproduces the exact
definitions, and includes 22 intentional theorem placeholders. The
Solution imports the proof library, repeats the same statements and
contexts, and supplies each proof. The library and Solution have no
source-level admissions or custom axioms.

Completed preparation checks, from the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
```

The metadata was also validated against the official v0.4 schema.
The manuscript was compiled and its pages inspected. These are source,
metadata, arithmetic and document checks; they do not establish Lean
kernel acceptance.

Remaining verification commands, from `lean/`, in the intended verifier
environment:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MultiplicityBalance/comparator.json
```

Follow the trusted verification environment's isolation requirements for
Comparator. The configuration requests NanoDa and allows only `propext`,
`Quot.sound`, and `Classical.choice`. Lean compilation, the runtime axiom
audit, Comparator and NanoDa have **not run** in this preparation. External
verifier dependencies and their runtime installation belong to that
environment; no compilation is needed to inspect this draft package.

The substantive result is the complete positive-count balance
characterization with a constructive MSC counterexample for every
violation, the exact TV robustness threshold, and the all-individual score
contraction. It does not establish a general substitution-model ML
extension, missing-data theorem, or new robust conflicting-triplet method.
Keep [the formal boundaries](docs/SCOPE.md) visible in any submission.

The coordinating review and deterministic final archive accompany this
package. Rebuild with `python3 checks/package_submission.py` and verify
byte identity with `python3 checks/package_submission.py --check`. The
payload manifest is `SUBMISSION_FILES.sha256`; the archive checksum is
`submission.zip.sha256`. Neither archiving nor checking submits work externally.
