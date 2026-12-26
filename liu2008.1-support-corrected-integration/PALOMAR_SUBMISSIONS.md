# Palomar submission preparation

One question is contained in this directory. Its project layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

| Field | Value |
| --- | --- |
| Question | `liu2008.1` |
| Project path | `liu2008.1-support-corrected-integration/lean` |
| Challenge module | `BestSupport.Challenge` |
| Solution module | `BestSupport.Solution` |
| Challenge namespace | `BestSupportChallenge` |
| Theorem targets | 34, listed in `comparator.json` |
| Metadata | `palomar/BestSupport/formalization.yaml` |
| Toolchain | Lean / Mathlib `v4.37.0-rc1` |
| Present status | Source-reviewed, uncompiled proof draft; not submitted |

`Challenge.lean` and `Solution.lean` each import only Mathlib. Their definitions are copied from `BestSupport/Defs.lean`, with only the namespace and open declarations adjusted. The Challenge lists all theorem statements with specification holes. The Solution contains the corresponding actual proof blocks from `BestSupport/Main.lean`; it does not import the Challenge or delegate to an unchecked local axiom.

## Source checks already run

From this question directory:

```sh
python3 lean/scripts/sync_submission.py --check
python3 checks/verify.py
```

## Validation commands prepared for later execution

These commands were **not run** as part of this uncompiled draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Run the installed Palomar comparator using `palomar/BestSupport/comparator.json`.

The comparator configuration permits only `propext`, `Quot.sound` and `Classical.choice`, and enables NanoDa. The axiom audit prints the dependencies of all 34 library targets. These settings describe the intended validation, not a recorded successful run.

## Claim boundary

The submission covers the analytic and deterministic statements listed in the paper's correspondence table. The paper's explicit exponential change of variables and event interpretation connect the interval-integral theorem to the no-data coalescent experiment; a probability-space construction of the whole process is not claimed. The full adaptive inner-sample optimization requested by the original authors remains open. The metadata records these limits and the lack of compiled validation.

Before an actual external submission, run the validation above and retain its output. This package does not claim Palomar acceptance or a successful external submission.

## Archive and reproducibility

`submission.zip` contains the complete question directory. After extraction, use
`liu2008.1-support-corrected-integration/lean/` as the project root. The archive
includes the manuscript, source proofs, configurations, and file digests.

From this question directory, reproduce the source audit and archive with:

```sh
python -m pip install -r checks/requirements.txt
python checks/package.py --schema /path/to/formalization.yaml/schema/v0.4.schema.json
sha256sum -c checks/SHA256SUMS
sha256sum -c submission.zip.sha256
```

The published schema is in
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml).
Omitting `--schema` runs the other source checks and records schema validation as
not requested. ZIP timestamps are fixed; exact archive reproduction also requires
the same input PDF, whose metadata can change on regeneration.
