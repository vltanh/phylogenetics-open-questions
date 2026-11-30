# Prepared Palomar submission package

**State:** Prepared layout and metadata; source-reviewed proof draft. Not submitted, compiled, compared, or registered. The current claim is conditional on an explicit published slim-compatibility theorem and covers the main paper's deterministic results only.

The layout follows fischer2025-perfect.3-fixing-taxon-extremum and the Palomar submission instructions inspected on 29 November 2026. Before any actual submission, read the current [submission service instructions](https://submit.palomar-registry.org/llms.txt) and [Palomar contributing guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md). Server verification and registration are separate stages.

## Repository selection

For this directory inside vltanh/phylogenetics-open-questions:

| Field | Repository-relative value |
|---|---|
| Repository | vltanh/phylogenetics-open-questions |
| Revision | Exact `source_commit` in `PALOMAR_SUBMISSION.json` |
| Selected project | alon2014.3-fully-closed-subsets/lean |
| Comparator | alon2014.3-fully-closed-subsets/lean/palomar/ClosedQuartets/comparator.json |
| Metadata | alon2014.3-fully-closed-subsets/lean/palomar/ClosedQuartets/formalization.yaml |
| Challenge module | ClosedQuartets.Challenge |
| Solution module | ClosedQuartets.Solution |
| Target namespace | ClosedQuartetsChallenge |

A branch name is not a revision pin. One comparator configuration selects all fourteen deterministic targets and corresponds to one submission.

The repository-root Apache-2.0 license governs the repository snapshot. A copy is included in this question directory for a standalone export. If preparing a public standalone export, retain the entire question directory as its root, use lean as the selected project, shorten the comparator and metadata paths accordingly, and retain LICENSE at the export root.

## Pinned build environment

The package has a TOML Lakefile, committed manifest, Lean toolchain, canonical Mathlib Git URL, and full dependency revisions. These were inherited from the designated reference package. The Mathlib revision is 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 with Lean v4.37.0-rc1.

Every Lean source in this question directory has a module header. Definitions needed by other modules are public/exposed. The Challenge imports only Mathlib and carries copies of the canonical definitions; it does not import project proof modules. The Solution has the same fourteen theorem headers and invokes the proof modules.

Palomar's current checks apply to all regular Lean source files in a submitted repository, including other contained projects. A standalone export of this question avoids inheriting unrelated source from the monorepo. Do not claim a whole-repository source-header audit from this package's local check.

## Mechanical checks to run later

From the question directory, static and mathematical checks are:

    python checks/static.py
    python checks/verify.py --output checks/results.json

From lean, the future build and axiom audit are:

    lake build
    lake env lean scripts/Audit.lean

Then run the service's pinned Comparator and independent Nanoda verification using the selected configuration. Preserve their actual reports and exact source revision. Do not replace them with the existing static report.

The Challenge's fourteen holes are deliberate. The Solution and proof files have no holes in the draft. The permitted-axiom list is limited to propext, Quot.sound, and Classical.choice; a future audit must establish the actual dependency set.

## Scope that must remain visible

The semantic statement has a hypothesis named SlimCompatibilityTheorem. It is the published quartet case of Grünewald's theorem, including the ordinary concrete-tree representation and unused-taxon extension. It is not proved in this project. The recorded submission is the nontrivial new implication from that background theorem to full hereditary closure and the ASY witness upgrade.

The supplementary n/√log n proof note is outside the submission claim. Its probability proof is not among the compared declarations.

The formalization metadata and main paper must retain the uncompiled status until a successful report exists. No human expert review, author endorsement by the cited authors, mechanical success, editorial outcome, or registry identifier has been asserted.

## Scoped snapshot and archive

Use the immutable commit recorded in `PALOMAR_SUBMISSION.json` on the separate `palomar/quartet-full-closure-20261129` branch. Its tree contains only this question directory and the root Apache-2.0 license. The review branch adds the question directory to main; it is not the Palomar source selection.

`submission/source.zip` reproduces the scoped source tree. `submission/manifest.sha256` records every uncompressed source file; `source.zip.sha256` records the archive. The descriptor and submission-output directory are excluded from the snapshot to avoid self-referential hashes. The companion threshold note is included for review but is outside the compared mathematical claim. This package has not been externally submitted.
