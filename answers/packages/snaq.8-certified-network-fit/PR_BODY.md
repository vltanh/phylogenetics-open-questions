## Question and prior answer

`snaq.8` asks for network extensions of quartet-CF goodness-of-fit tests. **Cai and Ané (2021),
doi:10.1093/bioinformatics/btaa863, already answer that broad request**, with an implemented
network test. This PR is marked **Partial** for a concrete finite-sample extension and formalization.

The prior-work audit covers the repository, remote refs, all-state PR searches and related manuscripts, including the `nanuq.3` and `snaq.7` results.

## Results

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
- The manuscript, Lean proofs, exact checks and independent Challenge are available in the package.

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

Exact checks cover predictive masses, tree-ray bounds, dependent quartet rows, finite composite nulls, null rejection probabilities, parameter round trips, boundary perturbations, independent closed-face profiles, rational grids and free-order saturation. Target headers and definitions match. The metadata validates against the v0.4 schema.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
