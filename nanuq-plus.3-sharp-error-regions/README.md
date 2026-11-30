# Sharp error budgets for quartet reticulation signals

A constructive **partial answer to `nanuq-plus.3`**. The full catalogue question remains open.

For an observed quartet concordance vector with sorted entries `low ≤ middle ≤ high`, the smallest **per-true-topology conditional error cap** allowing a true tree is exactly `middle − low`. For the larger cut-CF locus it is `min(middle − low, high − middle)`. These statements allow an unknown asymmetric stochastic confusion matrix.

The paper also gives the complete error region for any bounded interval of true minor-quartet probabilities, explicit attaining matrices, and sharp coordinate-uncertainty corrections. A supplied deterministic uncertainty radius `η` replaces either margin `E` by `max(0, E − 2η)`. Positive, distinct observations have both an explicit finite-positive tree-plus-error explanation at the sharp cap and a finite-positive 4-cycle explanation with no error.

## Files

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Exact-rational algorithm](checks/error_regions.py), [independent checks](checks/verify.py), and [worked output](checks/example.json).
- [Lean definitions](lean/QuartetErrors/Defs.lean) and [proof-library entry point](lean/QuartetErrors/Main.lean).
- [Palomar Challenge](lean/palomar/QuartetErrors/Challenge.lean), [Solution](lean/palomar/QuartetErrors/Solution.lean), [Comparator configuration](lean/palomar/QuartetErrors/comparator.json), and [formalization metadata](lean/palomar/QuartetErrors/formalization.yaml).
- [Verification and exact statement mapping](VERIFICATION.md), [source and selection notes](RESEARCH_NOTES.md), and [submission instructions](SUBMISSION.md).

## Run the exact algorithm

From this directory:

```sh
python checks/error_regions.py 1/2 3/10 1/5 --epsilon 1/10 --eta 1/100
python checks/verify.py
python checks/static_package.py
```

The command returns all three topology thresholds, both overall thresholds, interval feasibility with an explicit true CF and full channel, box witnesses, and a 4-cycle witness when its strict hypotheses hold. Arithmetic uses Python's exact rational numbers and needs no external packages.

For `(1/2, 3/10, 1/5)`, the sharp tree error cap is `1/10`. A true tree vector is `(5/9, 2/9, 2/9)` and the channel resets to topology 1 with probability `1/10`. The same observation has 4-cycle parameters `(γ,a,b) = (2/5,1/2,3/4)`.

## Verification status

**Source-reviewed, uncompiled Lean draft.** All 16 exported proof statements have complete scripts and identical Palomar Challenge/Solution signatures. The proof library and Solution contain no `sorry`, `admit`, custom axioms, or unsafe declarations. The Challenge intentionally contains 16 statement placeholders. These facts are source checks, not kernel certification.

The exact-rational checker passes 7,644 interval cases, 3,681 full-channel replays, 17,290 uncertainty-box relations, 45 4-cycle inverse cases, and 91 tree-threshold cases. Mathematical review checked the stochastic-channel construction and both sharp box identities. **Lean elaboration, kernel checking, the axiom audit, Comparator, and NanoDa have not run.** The package supplies their inputs and clearly records that status.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`; the pinned toolchain and dependency manifest are inherited from that reference.

## Scope

The bound is conditional on each true quartet topology. It is not the mean fraction of miscalled loci, a bootstrap score, or an estimate from sequence data. We study one quartet at a time. No common whole-gene-tree estimator is constructed across overlapping quartets, and no statistical calibration of NANUQ+ test levels is claimed.

The tree and 4-cycle CF formulas are published model inputs. The new formal statements concern those explicit probability formulas. A 4-cycle's known triangular image is credited to Baños; the paper supplies an explicit rational section to construct the sharp ambiguity.

Finite positive branch lengths are distinguished from their closed-locus limits. In particular, a zero observed coordinate cannot come from an all-positive true distribution under a cap below one.

## Complete submission bundle

- [submission.zip](submission.zip): manuscript, proof drafts, pinned project, checks, and Palomar inputs.
- [manifest.json](manifest.json) and [submission.sha256](submission.sha256): source-file and archive checksums.
- Run `python checks/static_review.py` for the independent package consistency checks and `python checks/package.py` to regenerate the archive.

The archive is prepared for submission; no external submission or kernel verification is claimed.
