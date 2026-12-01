# Prepared Palomar package

**Question:** `kolbow2026.1`. **Result:** Claimed. **Submission:** prepared, not sent.

## Historical intake coordinates

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Source commit | `55b69b8e91eabb6fc2ab8b5f5b4639d880e27371` |
| Project | `lean` |
| Metadata | `lean/formalization.yaml` |
| Comparator configuration | `lean/palomar/SharedQuartet/comparator.json` |

[Browse the isolated source](https://github.com/vltanh/phylogenetics-open-questions/tree/55b69b8e91eabb6fc2ab8b5f5b4639d880e27371) or download
[source.zip](source.zip). The historical link identifies the original PR source. The refreshed archive contains the current repaired and checked canonical package, with this question at repository root; its bytes are identified by `manifest.json`, not by the historical commit. It contains no unrelated historical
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

The pinned full build and all 19 original target axiom audits pass. Both Lean and NanoDa Comparator kernels accept the solution. A complete audit covers 286 project/Solution declarations and finds only standard dependencies. The concrete finite recurrence, descent, stochasticity, stabilization, uniqueness and state/continuation counts are kernel-checked. Specialist human review and external submission remain pending. Continuous-time NMSC interpretation, exchangeability, scheduling, root suppression, Python refinement and RAM costs remain explicit paper arguments.

For a later submission, use the immutable coordinates above in Palomar's intake.
Its protected workflow performs the required build, comparison, and independent
kernel verification. No external submission or acceptance is asserted here.

Rebuild this delivery wrapper from the question root with `python3 checks/package.py`. The source archive excludes the wrapper and dependency/build caches; all stored bytes are checked against their source files.
