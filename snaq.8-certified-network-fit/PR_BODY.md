## Question and prior answer

`snaq.8` asks for network extensions of quartet-CF goodness-of-fit tests. **Cai and Ané (2021),
doi:10.1093/bioinformatics/btaa863, already answer that broad request**, with an implemented
network test. This PR is marked **Partial** for a concrete finite-sample extension and formalization.

The initial and final audits covered main, all remote refs (323 at the final refresh), all-state
PR searches, and related manuscripts. No previous original result package for `snaq.8` was found;
prior literature screens and the related `nanuq.3` and `snaq.7` results are explicitly credited.

## What this adds

- Exact finite-sample evidence for a full candidate CF model under arbitrary dependence between
  quartet rows from the same locus, using established universal inference and e-value methods.
- A global model-infimum theorem and the correct lower-certificate direction. A local numerical
  fit gives the opposite bound and cannot certify rejection of the continuous parameter class.
- An exact rational tree-ray envelope, finite numerical model-list scorer, nested model-size
  lower-confidence interpretation, and explicit no-power and dependent-product boundaries.
- One self-contained directory with paper/PDF, matching Lean proof draft, exact checks, and a
  pinned 28-target independent Palomar Challenge/Solution package.

The code does **not** implement continuous network-class optimization, identify historical
reticulation count, or justify same-test-data selection of candidate lists or topology constraints.
Positive CFs and independent whole loci are assumed; within-locus quartet dependence is unrestricted.

## Attribution and validation

Universal inference (Wasserman–Ramdas–Balakrishnan), its composite-likelihood extensions (Nguyen;
Nguyen–Bagnall-Guerreiro–Jones), and arithmetic e-value merging (Vovk–Wang) are prior art. The
contribution is the explicit quartet application, computable profiles, and formal/certificate package.

Rational checks pass for 3,280 words, 51,408 tree-ray comparisons, 8,400 joint-locus paths,
48 type-I checks, three deeper nonzero rejection tests, and 486 finite composite paths. Independent
agent review checked the main mathematics and paper/source alignment. All 28 headers and copied
definitions match; proof sources and Solution contain no admissions/custom axioms; v0.4 metadata
validates.

**Lean compilation, kernel replay, axiom audit, Comparator/NanoDa, human review, and external
Palomar submission have not been performed.** This is a source-reviewed proof draft, as requested.
