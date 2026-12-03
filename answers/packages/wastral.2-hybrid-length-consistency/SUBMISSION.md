# Palomar handoff

The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and is prepared for local reproduction and submission tooling. **No external submission or acceptance is claimed.**

| Item | Path |
| --- | --- |
| Project directory | `lean/` |
| Proof entry point | `lean/HybridConsistency/Main.lean` |
| Independent challenge | `lean/palomar/HybridConsistency/Challenge.lean` |
| Solution | `lean/palomar/HybridConsistency/Solution.lean` |
| Comparator configuration | `lean/palomar/HybridConsistency/comparator.json` |
| Metadata | `lean/palomar/HybridConsistency/formalization.yaml` |
| Axiom audit | `lean/scripts/Audit.lean` |
| Manuscript | `docs/paper.tex`, `docs/paper.pdf` |

There are **53** target theorems. The Challenge includes its own definitions, including the density and probability-integral quantities, and imports Mathlib only; it imports no project proof or result. The Solution uses the matching proof library. The Challenge has intentional target placeholders; the library and Solution have no admitted proofs or custom axiom declarations. Dependencies match the reference package: Lean and Mathlib `v4.37.0-rc1`, with the copied lockfile fixing the actual dependency revisions.

## Reproduce the static and mathematical checks

From this question directory:

```bash
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/independent_ctmc.py
python checks/verify_weighting.py
```

The independent CTMC checker requires SymPy; the general-weight checker requires SymPy and mpmath. The other checks use Python's standard library. The PDF can be built by running LaTeX twice on `docs/paper.tex`; compilation output may be directed to a temporary directory.

## Reproduce the Lean checks

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. Use `palomar/HybridConsistency/comparator.json` for Comparator. The pinned build, audit and Comparator passed for all 53 original targets with Lean, NanoDa and verified con-ron.

The formal scope includes explicitly integrated finite Kingman histories, pointwise density algebra, actual probability-integral inequalities, sharp calibrated-channel preservation, and finite objective guarantees. The MSC construction, elementary density integration and Laplace-law identification, conditional-expectation observation-model reduction, and standard global statistical-consistency bridges are not represented as proved Lean results. The mean-contrast identity enters the main integral theorem explicitly. The broad original question remains partial.

The source archive has a manifest and a deterministic checksum.

## Isolated source snapshot and archive

The review PR records a separate immutable source commit containing this question directory and the repository's root LICENSE. This isolates the submitted Lean project from unrelated historical Lean sources in the parent repository. That snapshot records the initial source review. The catalogue archive contains the current proofs, manuscript and checks.

`PALOMAR_SUBMISSION.json` records the historical standalone source commit. To rebuild the catalogue archive, run `python checks/build_submission.py`. `MANIFEST.sha256` records every archived source and the root license; `submission.zip.sha256` records the ZIP digest.
