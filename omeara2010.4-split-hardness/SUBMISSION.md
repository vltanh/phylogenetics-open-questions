# Palomar submission preparation

**Catalogue: Partial. Results: Claimed. Lean: source-reviewed, uncompiled.** No submission, acceptance, successful build, or comparator run has occurred.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`, pinned Lean project in `lean/`, substantive definitions/proofs under `lean/SpeciesSplit/`, standalone comparator challenge and solution under `lean/palomar/SpeciesSplit/`, and scripts under `lean/scripts/`.

## Prepared files

- `docs/paper.pdf` and `docs/paper.tex` — complete draft with exact scope and prior-art credit.
- `lean/SpeciesSplit/Defs.lean`, `Main.lean`, `Represented.lean` — complete library proof scripts.
- `lean/palomar/SpeciesSplit/Challenge.lean` — standalone definitions plus deliberate theorem holes; imports only Mathlib.
- `lean/palomar/SpeciesSplit/Solution.lean` — same theorem signatures, using the substantive proofs.
- `lean/palomar/SpeciesSplit/comparator.json` — all 44 declarations, standard axioms only, Nanoda enabled.
- `lean/palomar/SpeciesSplit/formalization.yaml` — official v0.4 metadata; source review and formal boundary explicit.
- `lean/palomar/SpeciesSplit/formalization.schema.json` — bundled official schema for reproducible validation.
- `lean/scripts/Audit.lean` — future transitive-axiom/dependency audit after compilation; never imports Challenge.
- `palomar-submission.zip`, `SHA256SUMS.txt` — deterministic archive and complete payload hashes.

## Submission description

This is a partial response to O'Meara's 2010 request for improved split moves. It claims an exact signed-cut representation and default-weight NP-completeness for **both total-locus and represented-locus** triplet scores, the latter by explicit polynomial padding. The total-locus solver is an exact rational oracle parameterized by a cover of negative coefficients; the represented-locus solver is an exponential exact reference oracle. The finite Lean draft proves scoring algebra and the reduction equivalence, not complexity classes or generic raw-tree extraction. The species-specific denominator found in Brownie's missing-data code is now covered by a second exact-neutral reduction; finite-precision execution and realized Monte Carlo tables remain outside the theorem. Duplication-only bipartition work and the distinct guide-tree Bayesian dynamic program are credited as prior literature.

## Checks already performed

Run `python checks/verify.py` for exact numerical/model checks. Run `python lean/scripts/check_package.py` for synchronized definitions, all theorem signatures, placeholder exclusion, and metadata schema validation. These have passed; they do not invoke Lean. Paper PDF was generated and visually checked separately.

Rebuild the deterministic payload with:

```sh
python lean/scripts/build_submission.py
```

## Deferred formal review

The project pins Lean and Mathlib `v4.37.0-rc1`; its manifest is adapted from the requested reference package. A future reviewer can build from `lean/` and run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Then run the official comparator using `palomar/SpeciesSplit/comparator.json`. Do not infer successful execution from the presence of these commands. Actual transitive axioms are unmeasured; the allowed set is `propext`, `Quot.sound`, and `Classical.choice`.

Authorship is marked as an AI-assisted draft awaiting maintainer review. Source authors have not been contacted. The archive is prepared for review/submission; external publication or third-party submission is not represented as complete.
