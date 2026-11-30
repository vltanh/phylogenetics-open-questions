# Palomar handoff

## Status: Claimed

The completed fitted composite-ML algorithm and consistency theorem answer
`smrt.3` under the original clock-CFN theoretical setting, for arbitrary
positive observation-independent counts with equal-locus normalization.
The suggested specialized conflicting-triplet method is optional.
This is an **uncompiled research submission package**. It has not been submitted
to Palomar or accepted by any review process.

- Project: `smrt.3-multiplicity-balance/lean`
- Challenge: `palomar/MultiplicityBalance/Challenge.lean`
- Solution: `palomar/MultiplicityBalance/Solution.lean`
- Configuration: `palomar/MultiplicityBalance/comparator.json`
- Metadata: `palomar/MultiplicityBalance/formalization.yaml`
- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The independent Challenge imports only Mathlib, reproduces the exact
definitions, and includes 42 intentional theorem placeholders. The
Solution imports the proof library, repeats the same statements and
contexts, and supplies each proof. The library and Solution have no
source-level admissions or custom axioms.

Completed preparation checks, from the question directory:

```sh
python3 checks/verify.py
python3 checks/verify_ml.py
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

The substantive results include the positive-count balance
characterization, constructive MSC counterexamples, sharp TV threshold,
all-individual score contraction, genuine clock-CFN mixture realization,
global profile ML, KL equality, and the explicit species-triple error bound.
The statistical theorem assumes a common fixed positive rate, or a fixed
finite iid positive-rate law; heterogeneous laws require the stated mean
margin condition. General substitution-model consistency, missing-data
theory, and a new robust conflicting-triplet method are further extensions.
The positive empirical ML theorem is formalized; zero-count boundary
handling uses the ordinary closed-model limiting argument recorded in the
paper and checked implementation. Real.log at zero is not treated as a
valid positive-observation likelihood.
Keep [the formal boundaries](docs/SCOPE.md) visible in any submission.

The coordinating review and deterministic final archive accompany this
package. Rebuild with `python3 checks/package_submission.py` and verify
byte identity with `python3 checks/package_submission.py --check`. The
payload manifest is `SUBMISSION_FILES.sha256`; the archive checksum is
`submission.zip.sha256`. Neither archiving nor checking submits work externally.
