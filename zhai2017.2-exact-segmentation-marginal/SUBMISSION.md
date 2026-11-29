# Palomar submission package

This directory is a complete **draft submission package** for question `zhai2017.2`. It follows the reference layout: manuscript in `docs/`, a pinned Lean project in `lean/`, and independent Challenge, Solution, Comparator configuration, and metadata in `lean/palomar/GeoPIPMarginal/`.

**Verification status:** agent-reviewed and uncompiled. There are no proof-development holes; the 26 Challenge placeholders are intentional. No kernel verification, axiom audit, Comparator acceptance, or external submission has occurred. This status must accompany any upload.

## Entry points

| Item | Path relative to this directory |
|---|---|
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Lean project | `lean` |
| Toolchain | `lean/lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) |
| Dependency lock | `lean/lake-manifest.json` |
| Challenge module | `GeoPIPMarginal.Challenge` |
| Solution module | `GeoPIPMarginal.Solution` |
| Comparator configuration | `lean/palomar/GeoPIPMarginal/comparator.json` |
| Metadata v0.4 | `lean/palomar/GeoPIPMarginal/formalization.yaml` |
| Static package checker | `lean/scripts/package_sources.py --check` |
| Axiom audit to run later | `lean/scripts/Audit.lean` |
| Scope and coverage record | `VERIFICATION.md` |
| Original-source review | `SOURCE_AUDIT.md` |

The Challenge imports Mathlib only and repeats all model definitions. It therefore does not receive the submitted theorem proofs through imports. The Solution uses identical copied definitions and signatures with wrappers invoking the proof development. The static generator keeps those copies synchronized. Comparator has 26 theorem targets and no definition holes.

`SUBMISSION.json` is a local manifest of these entry points, not an asserted Palomar API schema. [submission.zip](submission.zip) is the portable upload archive, with files at its root. Rebuild it with `python3 checks/package.py`. The builder records file hashes in `SHA256SUMS.json` and excludes the archive itself, build caches, Python bytecode, and LaTeX intermediates. The pinned dependency manifest supplies reproducibility without vendoring Mathlib.

## Review boundary

The submission proves a scalar elimination and dynamic-program characterization for independent category labels and a **given alignment**. It includes exact posterior first moments of visible and invisible blocks. Its infinite histories are actual lists of block lengths; the codec connects them to positive compositions and zero runs. PIP pruning, tree search, joint alignment inference, runtime on biological data, and floating-point error guarantees are outside the formalized claims.

The original authors already suggested that empty-block summation could be reduced to a finite dynamic program. This manuscript supplies the explicit reduction and its checked implementation; it does not assert the first discovery of efficient computability or general weighted epsilon elimination. The source authors have not been contacted, and their endorsement is not claimed.

See the README for future build and Comparator commands. The request for this work did not require compilation, so the supplied package preserves the distinction between completed proof scripts and machine-verified proofs.
