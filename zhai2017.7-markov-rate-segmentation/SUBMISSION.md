# Palomar submission package

This is a complete draft package for `zhai2017.7`, following the reference question-directory layout. **Status: agent-reviewed, uncompiled.** The 35 Challenge placeholders are intentional; the development and Solution have no proof holes. No external submission, Lean build, kernel audit, or Comparator acceptance has occurred.

| Item | Relative entry point |
|---|---|
| Paper | `docs/paper.pdf`, `docs/paper.tex` |
| Lean project | `lean` |
| Toolchain | `lean/lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) |
| Dependency lock | `lean/lake-manifest.json` |
| Challenge module | `MarkovGeoPIP.Challenge` |
| Solution module | `MarkovGeoPIP.Solution` |
| Comparator configuration | `lean/palomar/MarkovGeoPIP/comparator.json` |
| Metadata v0.4 | `lean/palomar/MarkovGeoPIP/formalization.yaml` |
| Static synchronization | `lean/scripts/package_sources.py --check` |
| Future axiom audit | `lean/scripts/Audit.lean` |
| Scope and validation | `VERIFICATION.md` |

Challenge imports only Mathlib and copies complete definitions. Solution independently declares the same definitions and replays every proof under the same Challenge namespace. This avoids invalid wrappers between separately declared model structures. The source generator synchronizes the copied definitions, theorem signatures, and complete proof bodies.

The user-facing result is an exact fixed-alignment likelihood, count-moment, and **joint category-labelled MAP history** evaluator. It is not category-marginal segmentation MAP or an alignment/tree estimator. Its stated block-probability interface, normalization assumptions, and uncompiled status must accompany the submission.

Run `python3 checks/package.py` after finalizing the manuscript PDF and metadata. It produces deterministic `submission.zip` and `SHA256SUMS.json`, with the question-directory contents at the archive root and the Lean project at `lean/`. It excludes itself as an archive, build caches, Python bytecode, and LaTeX intermediates, and checks all archive bytes against the source files. It neither invokes Lean nor submits externally.

`SUBMISSION.json` is a local entry-point manifest, not an asserted Palomar service API schema. The original source authors were not contacted and their endorsement is not claimed. The metadata credits the proposed extension and classical weighted epsilon elimination and records AI preparation and agent review.
