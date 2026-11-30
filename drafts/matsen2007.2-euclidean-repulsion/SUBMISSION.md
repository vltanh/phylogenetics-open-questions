# Palomar submission package

**Question status: Partial. Proof status: source-reviewed, uncompiled draft.**

The directory follows the requested
`fischer2025-perfect.3-fixing-taxon-extremum` layout and supplies all source
artifacts. No submission has been sent and no registry acceptance is claimed.

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Question | `matsen2007.2` |
| Project path | `matsen2007.2-euclidean-repulsion/lean` |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib immutable revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Challenge | `EuclideanRepulsion.Challenge` |
| Solution | `EuclideanRepulsion.Solution` |
| Namespace | `EuclideanRepulsionChallenge` |
| Comparator | `palomar/EuclideanRepulsion/comparator.json` |
| Metadata | `palomar/EuclideanRepulsion/formalization.yaml` |
| Exported targets | 22 |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` |

The Challenge imports canonical definitions without proof results. The
Solution repeats every target statement exactly and invokes the
corresponding mathematical library proof. The comparator configuration
enables NanoDa, but neither comparator nor NanoDa has been executed.

`SUBMISSION.json` is a machine-readable handoff descriptor, not an assertion
that a Palomar service API accepts an undocumented payload. The immutable
repository revision should be taken from the eventual PR commit when the
maintainer submits; no uncommitted revision is invented here.

## Reproduce the archive

```sh
python3 checks/verify.py
python3 checks/static_check.py
python3 checks/build_package.py
```

`submission.zip` contains the paper, substantive Lean development,
Challenge/Solution/comparator/metadata, exact classifier and checks,
documentation, dependency lock, and license. `MANIFEST.sha256` covers
every payload file; `submission.sha256` records the archive hash. Zip
ordering, timestamps and permissions are fixed, so repeating the build
without source changes reproduces the same archive bytes.

The archive is ready for review and subsequent formal checking. Outstanding
steps are Lean elaboration/kernel checks, comparator/axiom audit, and
maintainer review/submission. The original unrestricted parameter-region
question is intentionally marked Partial.
