# Palomar submission package

Status: **Partial result; proof draft prepared for verification.** No Palomar submission has been made.

| Field | Value |
|---|---|
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Branch | `research/durand2011-selection-calibration-20261129` |
| Project directory | `durand2011.1-diploid-selection-calibration/lean` |
| Challenge module | `DSelection.Challenge` |
| Solution module | `DSelection.Solution` |
| Comparator config | `palomar/DSelection/comparator.json` |
| Metadata | `palomar/DSelection/formalization.yaml` |
| Targets | 57 |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

Use the immutable commit identified by the pull request when submitting. The branch URL in metadata is a valid preparation coordinate; do not assume future main contains the package.

## Prepared and checked

The Challenge imports only Mathlib and reproduces the statement definitions byte for byte. The Solution imports the implementation and restates the exact Challenge signatures. The source contains no proof admissions or custom axioms outside the deliberately incomplete Challenge. Static checks cover all 57 targets; metadata validates against the official v0.4 schema. Independent exact rational checks cover 7,311 cases, including genotype sampling, arbitrary spectra, cumulative selection, both-sister classification, and finite word probabilities. The extension additionally checks 9,658 ternary words, 286 nondegenerate experiments plus four undefined cases, 1,430 exact tails, 890 leave-two-out identities, and 203 biological sign-family/frequency-interval cases.

## Required execution before a verified submission

```sh
cd durand2011.1-diploid-selection-calibration
python3 checks/verify.py
python3 checks/verify_finite_loci.py
python3 lean/scripts/check_package.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DSelection/comparator.json
```

The Comparator command follows the reference package. Comparator has been part of Lean/Lake since v4.35.0, so the pinned v4.37.0-rc1 project needs no separate Comparator package dependency; see the [official migration notice](https://github.com/leanprover/comparator). Its sandbox and external-kernel prerequisites must be present in the execution environment. NanoDa is enabled in the configuration. Compilation, the axiom audit, Comparator and NanoDa have **not** been executed; the package must not be described as kernel-verified or successfully submitted.

The PDF can be rebuilt with `latexmk -pdf paper.tex` inside `docs`, or `tectonic paper.tex` in an environment configured for Tectonic. The source-level theorem map appears in the manuscript and metadata. The original Durand question remains Partial even if the submitted targets later pass formal verification.
