# Palomar submission package

**Catalogue question:** `gavryushkin2016.7`  
**Overall result:** **Partial**  
**Claimed advance:** full dated geometric extension for the stated metric; exact product geodesic reductions; explicit O(n²) nearest-point projection for fixed dates.  
**Lean status:** independently source-reviewed; deliberately uncompiled.

This follows the structure of `fischer2025-perfect.3-fixing-taxon-extremum`. The archive contains the paper, executable checks, canonical Lean modules, independent Challenge and Solution, comparator configuration, official-schema metadata, pinned toolchain/dependencies and a prepared axiom/dependency audit.

## Submission components

| Component | Location |
|---|---|
| Manuscript | `docs/paper.pdf`, `docs/paper.tex` |
| Exact source/formal map | `THEOREMS.md` |
| Canonical library | `lean/DatedProjection/` |
| Independent target statements | `lean/palomar/DatedProjection/Challenge.lean` |
| Independent full proof replay | `lean/palomar/DatedProjection/Solution.lean` |
| 32 target comparator configuration | `lean/palomar/DatedProjection/comparator.json` |
| Formalization metadata, v0.4 | `lean/palomar/DatedProjection/formalization.yaml` |
| Executable audit, prepared only | `lean/scripts/Audit.lean` |
| Manifest and upload archive | `MANIFEST.sha256`, `submission.zip`, `submission.zip.sha256` |

The Challenge uses `DatedProjectionChallenge` and contains 32 intentional placeholders. The Solution imports only Mathlib and replays all canonical proofs with this namespace; it imports neither Challenge nor canonical proofs. Full theorem interfaces and definitions are literal copies. Canonical proofs and Solution have no intentional holes or custom axiom declarations.

## Reproduce completed checks

From the question directory:

```bash
python checks/verify.py
python checks/projection.py --demo
python lean/scripts/sync_submission.py --check
python checks/package_check.py
```

To rebuild the deterministic archive after an intentional change:

```bash
python lean/scripts/sync_submission.py
python checks/make_submission.py
python checks/package_check.py
```

The PDF was built with two pdfLaTeX passes and visually inspected after rendering. TeX auxiliary files and page images are not part of the submission payload.

## Later formal verification

The toolchain is `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive pins in `lake-manifest.json`. A future verification run should build the library, elaborate Challenge and Solution with `lean/palomar` on the module search path, execute `scripts/Audit.lean`, and run Comparator/NanoDa using the supplied configuration. Only the standard axioms `propext`, `Quot.sound` and `Classical.choice` are permitted by that configuration.

Those steps have **not** been run. The user requested a proof draft without compilation. A source scan is not an executable axiom audit, and metadata validation is not proof elaboration. The paper and theorem map expressly identify the conditional geometric foundation interfaces. No external submission has been made.

## Disclosure and prior work

The manuscript and files were prepared with AI assistance under the direction of The-Anh Vu-Le. Collaborating agents reviewed the derivation and source interfaces. Human specialist review and publication-priority verification remain pending.

The PR must retain **Partial** status and acknowledge that sampled-ancestor coordinates and discrete extensions have been approached in the literature, notably Gavryushkin's 2016 GSA presentation. The proposed new results concern the continuous metric specified here. General polynomial `t`-geodesic computation remains open. PR307 supplies credited background for a distinct question; its needed mathematics and code utilities are included locally.
