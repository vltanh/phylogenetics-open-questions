# Palomar submission package

This directory is a complete **draft submission package** for question `zhai2017.2`. It follows the reference layout: manuscript in `docs/`, a pinned Lean project in `lean/`, and independent Challenge, Solution, Comparator configuration, and metadata in `lean/palomar/GeoPIPMarginal/`.

The pinned build and axiom audit passed. Comparator checked all 26 targets in Lean
and Nanoda. The 26 Challenge placeholders are intentional. [Verification record](VERIFICATION.md).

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
| Axiom audit | `lean/scripts/Audit.lean` |
| Scope and coverage record | `VERIFICATION.md` |
| Original-source review | `SOURCE_AUDIT.md` |

The Challenge imports only Mathlib and copies the model definitions. The generated Solution
replays the library proofs against those same definitions. Comparator checks 26 theorem targets.

`SUBMISSION.json` is a local manifest of these entry points, not an asserted Palomar API schema. [submission.zip](submission.zip) is the portable upload archive, with files at its root. Rebuild it with `python3 checks/package.py`. The builder records file hashes in `SHA256SUMS.json` and excludes the archive itself, build caches, Python bytecode, and LaTeX intermediates. The pinned dependency manifest supplies reproducibility without vendoring Mathlib.

## Review boundary

The submission proves a scalar elimination and dynamic-program characterization for independent category labels and a **given alignment**. It includes exact posterior first moments of visible and invisible blocks. Its infinite histories are actual lists of block lengths; the codec connects them to positive compositions and zero runs. PIP pruning, tree search, joint alignment inference, runtime on biological data, and floating-point error guarantees are outside the formalized claims.

The original authors already suggested that empty-block summation could be reduced to a finite dynamic program. This manuscript supplies the explicit reduction and its checked implementation; it does not assert the first discovery of efficient computability or general weighted epsilon elimination. The source authors have not been contacted, and their endorsement is not claimed.

The README gives the build and Comparator commands. [README](README.md).
