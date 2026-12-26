# Palomar submission package

Question: `pradhan2018.2`. Catalogue status: **Partial**.
Formalization status: **complete proof-script draft, agent-reviewed and uncompiled**.

The archive `submission.zip` preserves this question directory's layout.
After extraction, use `lean` as the project path, or use
`pradhan2018.2-exact-subset-sampling/lean` in the repository.

| Field | Value |
| --- | --- |
| Challenge module | `PPMSubset.Challenge` |
| Solution module | `PPMSubset.Solution` |
| Challenge namespace | `PPMSubsetChallenge` |
| Comparator configuration | `lean/palomar/PPMSubset/comparator.json` |
| Registry metadata | `lean/palomar/PPMSubset/formalization.yaml` |
| Manuscript | `docs/paper.pdf` and `docs/paper.tex` |
| Lean/Mathlib version | `v4.37.0-rc1` |
| Allowed standard axioms | `propext`, `Quot.sound`, `Classical.choice` |

Challenge imports `PPMSubset.Defs`, `PPMSubset.CyclicTransportDefs`, and
`PPMSubset.ProfileDefs`, all definition modules. Solution imports the substantive
development and restates the Challenge targets with identical signatures.
Definitions are shared directly, so no copied-definition exceptions are needed.
`lean/scripts/Audit.lean` is provided for a later axiom audit.

The structural continuation adds actual two-profile tree/chain/bundle and
zero-graft equivalences, inverse laws, and their count products. The classical
Lah/Prüfer closed formulas and stochastic-program refinement are clearly outside
the formal targets. A larger fixed-profile-count generating-function route is
included only as a labelled checkpoint, not a claimed theorem or formalization.

Run `python3 checks/package.py` from the question directory to regenerate
`submission.zip`, `submission.sha256`, and `manifest.json`. The archive excludes
itself, generated manifests, caches, and TeX auxiliary files. It includes the
paper, proof drafts, exact-arithmetic implementation, reproducibility checks,
schema, metadata, and this guide.

Before an actual Palomar submission, the recipient should run the pinned Lean
build, axiom audit, and Comparator/NanoDa commands documented in the main README.
No successful compiler check or external submission is represented by the
presence of this archive. Source authors have not been contacted or asked to
endorse this work.
