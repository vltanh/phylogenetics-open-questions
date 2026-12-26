# Palomar package instructions

**Status: Partial research result; source-reviewed, uncompiled Lean draft.** Prepared for review, not submitted.

Project root: `lean/`.

- Challenge: `palomar/UltrametricGaussian/Challenge.lean`.
- Solution: `palomar/UltrametricGaussian/Solution.lean`.
- Configuration: `palomar/UltrametricGaussian/comparator.json`.
- Metadata: `palomar/UltrametricGaussian/formalization.yaml`, official schema v0.4.
- Twenty-five literal matching target statements; independent Challenge definitions.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive dependency pins in `lake-manifest.json`.
- Intended permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. No custom axioms are introduced. This is an intended gate, not a reported runtime audit result.

The coordinating package process produces `submission.zip` with checksum and per-file manifest. The complete directory supplies the manuscript, implementation, literature screen, formal-scope ledger, and reproduction instructions.

Before any acceptance or kernel-verification claim, build the pinned Lean project, run `scripts/Audit.lean`, and run the Palomar Comparator with its configured independent kernel. None of those execution results is claimed here. The optional adaptive calculator is explicitly a floating-point prototype; only the default uniform p-value uses exact rational enclosures.

The principal formal dependencies and unmechanized probabilistic background are listed in Section 5 of the paper and in the metadata. Do not expand the formal claims beyond those stated targets during submission.

## Rebuild and check the archive

From this question directory:

```sh
python checks/check_sources.py
python checks/check_package.py
python checks/independent_profile.py
python checks/build_submission.py
```

`MANIFEST.sha256` records every payload file; `submission.zip.sha256` records the ZIP. The deterministic archive includes the paper PDF and source, independent proof targets and solution, calculator, metadata and review records. Its builder checks every archived byte against the source and performs ZIP-integrity verification. This is source-package validation, not an executed Lean or Palomar acceptance check.
