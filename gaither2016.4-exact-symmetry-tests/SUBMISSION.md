# Palomar draft submission package

**Catalogue status:** Partial. **Formal status:** full proof source supplied; source-reviewed and uncompiled. The package has been prepared but has not been submitted to Palomar.

| Field | Value |
|---|---|
| Question | `gaither2016.4` |
| Project directory in repository | `gaither2016.4-exact-symmetry-tests/lean` |
| Project directory within extracted archive root | `lean` |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Challenge module | `LocusSymmetry.Challenge` |
| Solution module | `LocusSymmetry.Solution` |
| Namespace | `LocusSymmetryChallenge` |
| Compared targets | 24, listed in `lean/palomar/LocusSymmetry/comparator.json` |
| Registry metadata | `lean/palomar/LocusSymmetry/formalization.yaml`, official v0.4 schema |
| Manuscript | `docs/paper.pdf`, source `docs/paper.tex` |
| Archive | `palomar-submission.zip` |
| Checksums | `SHA256SUMS`, `PALOMAR_ARCHIVE.sha256` |

The archive follows the reference directory structure and includes the manuscript, complete proof library, literal independent Challenge and corresponding Solution, pinned dependency manifest, prospective axiom audit, Comparator configuration, official metadata schema, source audit, independent numerical checks, exact algorithm and example data. All published items are under this one question directory. The Challenge contains intentional target holes; the substantive proof library and Solution do not.

The current result should be described as **Partial** in the PR, with a `partial` or equivalent existing repository label if available. The literature audit must remain visible: general permutation validity and exact opposing-cell conditioning are known methods; the package's claims are the precise finite-alphabet quartet specialization, whole-locus validity bridge, computation and graph encoding. The NP-completeness statement concerns a supplied threshold, not observed-score p-value evaluation.

Before representing this as a compiled Palomar solution, run the prospective commands in the README and resolve any elaboration issues. The user explicitly allowed an uncompiled Lean draft; no compilation, kernel audit, Comparator/NanoDa result, Palomar acceptance, or external author endorsement is claimed. No additional permission is needed merely to review, build or fix the draft.
