# Prepared Palomar package

**Question:** `kolbow2026.1`. **Result:** Claimed. **Submission:** prepared, not sent.

## Immutable intake coordinates

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Source commit | `55b69b8e91eabb6fc2ab8b5f5b4639d880e27371` |
| Project | `lean` |
| Metadata | `lean/formalization.yaml` |
| Comparator configuration | `lean/palomar/SharedQuartet/comparator.json` |

[Browse the isolated source](https://github.com/vltanh/phylogenetics-open-questions/tree/55b69b8e91eabb6fc2ab8b5f5b4639d880e27371) or download
[source.zip](source.zip). The archive exactly reproduces the files at this source
commit, with this question at repository root. It contains no unrelated historical
Lean projects. The ordinary review PR adds only the enclosing question directory.

The [manifest](manifest.json) binds the archive, source tree, dependencies, paper,
and every source file by SHA-256. The delivery wrapper is excluded from the sealed
source archive. After extracting the archive, `sha256sum -c` against
[source-files.sha256](source-files.sha256) verifies its contents. `SHA256SUMS`
checks the delivery files in this directory.

## Verification status

Exact executable checks and the static metadata/source-policy checks passed.
The paper was rendered and visually reviewed. The independent Challenge has
19 targets matching the Solution declarations and canonical definitions.
The Challenge alone intentionally contains admissions; the proof library and
Solution do not. See [verification.json](verification.json) for the recorded checks.

**Lean was not compiled.** Kernel replay, runtime axiom inspection, Comparator,
NanoDa, and external submission remain pending. Source review is not kernel
verification. The concrete finite recurrence, descent, stochasticity, stabilization, uniqueness and state/continuation counts are source-reviewed. Continuous-time NMSC interpretation, exchangeability, scheduling, root suppression, Python refinement and RAM costs remain explicit paper arguments.

For a later submission, use the immutable coordinates above in Palomar's intake.
Its protected workflow performs the required build, comparison, and independent
kernel verification. No external submission or acceptance is asserted here.
