## Question and prior answer

`snaq.8` asks for network extensions of quartet-CF goodness-of-fit tests. **Cai and Ané (2021),
doi:10.1093/bioinformatics/btaa863, already answer that broad request**, with an implemented
network test. This PR is marked **Partial** for a concrete finite-sample extension and formalization.

The initial and continued audits covered main, all remote refs (402 at the continued refresh), all-state
PR searches, and related manuscripts. No previous original result package for `snaq.8` was found;
prior literature screens and the related `nanuq.3` and `snaq.7` results are explicitly credited.

## What this adds

- Exact finite-sample evidence for a full candidate CF model under arbitrary dependence between
  quartet rows from the same locus, using established universal inference and e-value methods.
- A global model-infimum theorem and the correct lower-certificate direction. A local numerical
  fit gives the opposite bound and cannot certify rejection of the continuous parameter class.
- An exact rational tree-ray envelope, finite numerical model-list scorer, nested model-size
  lower-confidence interpretation, and explicit no-power and dependent-product boundaries.
- A **complete continuous four-cycle likelihood optimizer for a prescribed cycle order**:
  full stochastic image/fibre, three pooling cases, and a proof that the closed-image maximum
  equals the supremum over every positive finite parameter value. Freely varying each quartet's
  order instead saturates the simplex, so that relaxation has no power.
- One self-contained directory with paper/PDF, matching Lean proof draft, exact checks, and a
  pinned 36-target independent Palomar Challenge/Solution package.

The scoped four-taxon optimization is complete; the original question remains **Partial** here.
The code does **not** implement arbitrary coupled multi-quartet network optimization, identify historical
reticulation count, or justify same-test-data selection of candidate lists or topology constraints.
Positive CFs and independent whole loci are assumed; within-locus quartet dependence is unrestricted.

## Attribution and validation

Universal inference (Wasserman–Ramdas–Balakrishnan), its composite-likelihood extensions (Nguyen;
Nguyen–Bagnall-Guerreiro–Jones), and arithmetic e-value merging (Vovk–Wang) are prior art. The
four-cycle image was already described by Baños (2019), and order-restricted multinomial likelihood
methods are classical (Robertson 1978). The contribution is the explicit quartet application,
complete local continuous profiles, and formal/certificate package. Related CFN four-cycle and
NMSC internal-triangle repository packages were checked and concern different models.

Rational checks pass for 3,280 words, 51,408 tree-ray comparisons, 8,400 joint-locus paths,
48 type-I checks, three deeper nonzero rejection tests, and 486 finite composite paths. Independent
agent review checked the main mathematics and paper/source alignment. Additional four-cycle checks
pass for 375 parameter round trips, 381 boundary perturbations, 5,313 independent face profiles,
45,720 rational-grid comparisons, 1,771 saturation cases, and 24 nonzero exact null-size calculations.
All 36 headers and copied
definitions match; proof sources and Solution contain no admissions/custom axioms; v0.4 metadata
validates.

**Lean compilation, kernel replay, axiom audit, Comparator/NanoDa, human review, and external
Palomar submission have not been performed.** This is a source-reviewed proof draft, as requested.
