# Verification record

Question **moulton2024.5**. Catalogue status **Partial**. The mathematical claims
in the manuscript have written Lean proof drafts; those drafts are
**source-reviewed and uncompiled**.

## Mathematical and source review

The authoring, coordinating, and independent cross-review agents reviewed the local-characterization proof,
positive-weight coefficient isolation, completeness, positive singleton
calibration, and the four-taxon cancellation. The scope is arbitrary finite
families of nonempty clusters, including overlaps. The ranking theorem assumes
that every singleton cluster is present. Equality at one fixed weighting is
deliberately distinguished from equality at every positive weighting.

The source defines the actual maximal-proper-subcluster relation and constructs
Equal Splits coefficients by well-founded recursion on cluster cardinality. No
existence, uniqueness, local balance, or score equality conclusion is supplied
as an unproved hypothesis. `esCoeff_source_cases` proves that the combined
recursion has the three cases in equation (19) of the original paper. The
four-taxon example is connected to the actual recursive coefficients through a
finite rational recurrence certificate and uniqueness.

The continuation adds a fully written finite stationary-measure proof, the
directed return-path criterion, cut certificates, and a bridge to the literal
weighted FP/ES scores. The normalization retains zero columns as self-loops.
Restriction and injective-transport lemmas transfer a finite rational recurrence
certificate on Fin3 to every actual cluster of size at most three. The fixed-weight
formula is thus not assumed as an abstraction. Every rank-three system is covered,
regardless of its taxon count, overlaps, or missing singleton clusters.

Static API inspection used the pinned Mathlib sources. In particular, the
orientation of `Finset.sum_div`, the explicit `Finset.sum_attach` rewrites,
strict-subset cardinality decrease, and induction/finite-sum arguments were
reviewed. The continuation also inspected `Matrix.exists_mulVec_eq_zero_iff`,
`Finset.sum_congr_set`, `ReflTransGen` induction and monotonicity,
`map_ssubset_map`, `map_subset_map`, `subtype_map_of_mem`, and `Fin.castLEEmb`.
Such inspection cannot detect every elaboration or tactic failure.

## Completed executable checks

From this directory, `python checks/verify.py` returned:

```json
{
  "status": "passed",
  "exhaustive_families": 32902,
  "random_families": 400,
  "cluster_rows": 255071,
  "positive_ranking_witnesses": 2273,
  "cancellation_examples": 1,
  "input_regressions": 9,
  "one_source_families": 26250,
  "positive_coincidence_witnesses": 3483,
  "positive_coincidence_obstructions": 22767,
  "rank_three_weighted_formulas": 16552
}
```

The exhaustive part covers every nonempty family of nonempty clusters on one
through four taxa. The additional families on five through seven taxa use a
fixed random seed. An independent implementation of the source's three-case
recurrence checks the recognizer's combined recurrence, coefficient support,
nonnegativity, completeness, and the local criterion. Independently evaluated
scores confirm each generated strict ranking reversal. All arithmetic is exact
using rational numbers; no floating-point tolerance is involved. Input checks
include invalid taxa, duplicate and empty clusters, out-of-universe members,
floating-point weights, and weight-count errors. Empty cluster families are
accepted, consistently with the vacuous theorem.

For every covered one-source family, the strengthened checks independently
evaluate either the constructed positive weights or the separating-cut
coefficient sums against the original source recurrence. The cut sums are all
nonpositive and at least one is strictly negative, excluding every positive
weighting. Rank-three formulas are also checked at nonconstant rational weights.
These are certificate checks, not floating-point feasibility tests.

The separate rank-five example `checks/larger_cancellation.json` passed: its
supplied positive weights give common scores `41/9` at `a,b` and `25/9` at the
other four taxa. The solver recognizes the one-source class even though the
rank-three routine correctly reports it outside rank three. This is
supplementary finite evidence, not a separately formalized paper theorem.

`python checks/recognize.py checks/cancellation.json` reports equal input scores
of 3 for every taxon, failure of the universal positive-weight condition, and an
explicit positive weighting that strictly reverses a pair's order. Thus it also
checks that the implementation does not confuse fixed-weight and universal
coincidence.

`python checks/source_audit.py` passed with **52 matched theorem signatures**,
**35 literally copied definitions**, and metadata validated against the bundled
official **formalization.yaml v0.4** schema. It verifies:

- Challenge does not import the proof library, and Solution does not import
  Challenge;
- canonical, Challenge, and Solution theorem signatures match literally after
  whitespace normalization;
- Challenge contains only its 52 intentional theorem placeholders;
- proof-library and Solution source contains no intentional `sorry`, `admit`,
  custom `axiom`, or `native_decide`;
- the comparator target list and permitted standard axioms agree;
- the Lean version and Mathlib revision match the reference layout.

The source scanner is a consistency check, not a Lean parser or dependency
analysis. It does not establish successful elaboration.

## Manuscript and archive

The seven-page PDF was built from `docs/paper.tex` with pdfTeX, using two passes.
All seven rendered pages were visually inspected. No overfull-box or unresolved
reference warnings remained. The manuscript includes a numbered-claim-to-Lean
correspondence table and explicitly excludes Python refinement and machine-cost
formalization from its Lean scope.

`python checks/package.py` creates a deterministic source archive and manifest,
then reopens the archive to check member names, byte lengths, and SHA-256 hashes.
`submission/SHA256SUMS` records the archive and manifest digests. Running the
packager again without source changes produces the same archive bytes. This is
archive integrity, not proof verification.

## Checks prepared but not run

The package pins `leanprover/lean4:v4.37.0-rc1` and Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, following the requested reference
layout. `lean/scripts/Audit.lean` is an enforcing dependency audit: if run after a
successful build, it rejects axioms outside `propext`, `Classical.choice`, and
`Quot.sound` across the proof library and all solution targets.

Lean compilation, elaboration, kernel checking, execution of that axiom audit,
Palomar Comparator, and NanoDa have **not** been run. Possible elaboration or
library-API issues remain a downstream verification task. No external Palomar
submission, acceptance, or human line-by-line review is claimed. See
`submission/README.md` for the handoff procedure.

Finite enumeration supports the implementation and examples; it is not a proof
of the unrestricted theorems. Those claims rest on the manuscript arguments and
their matching, currently uncompiled Lean proof text.
