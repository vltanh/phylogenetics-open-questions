# ILS research: uncertainty, uneven sampling, and scalable correction

This batch develops three questions from 2011–2013 in parallel. The source
catalogue and the Fischer–Pott reference package now live at the repository
root; the `random-notes/` paths in the request refer to that earlier layout.
Selection started from main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
All three selected rows were open and had no draft attached on that snapshot.

## Selection and results

| Priority | Question | Reason to tackle it | Result in this batch | Remaining boundary |
| --- | --- | --- | --- | --- |
| 1 | [`allman2011-clades.2`](../../drafts/allman2011-clades.2-clade-uncertainty/) | A 2011 uncertainty question with a concrete exchangeability argument and a useful exact test. | An ancestral-block swap reverses the entire locus contrast, including unequal descendant blocks. Independent symmetric locus laws admit exact sign calibration conditional on magnitudes. A signed-sum dynamic program computes the test; an actual-tree counterexample shows why arbitrary tree laws cannot generally discard locus co-occurrences. | The continuous-time MSC construction is cited background, not implemented in Lean. Arbitrary polynomial invariants, general gene-tree estimation error, and full inference performance remain outside the result. |
| 2 | [`allman2013.2`](../../drafts/allman2013.2-transversal-star/variants/allman2013.2-sampling-balanced-star/) | The 2013 weighting question can be addressed by putting every sampling design on a common distance scale. | Average STAR after selecting one representative per species and reranking. A node formula evaluates the exact average in O(N n²) arithmetic operations per gene tree. Finite risk and weighted tail identities need no repeated sampling schemes. Actual four-leaf trees rule out a universal affine correction of ordinary multi-allele STAR distances even for counts (2,1,1). | Original STAR was already known to be consistent for mixed finite sampling schemes. The new result does not establish optimal model-specific weights, robustness to arbitrary estimated-tree error, or missing-species inference. MSC sampling consistency is an explicit external input. |
| 3 | [`helmkamp2012.1`](../../drafts/helmkamp2012.1-scalable-imac/) | The authors explicitly request an approximation to a factorial topology-enumeration calculation. | A coloured-mass sampler retains the exact within-locus dependence with a linear number of merge events. A uniform second-moment bound gives an additive median-of-means bias approximation using O(ε⁻² log(1/δ)) replicates. A separate grid procedure covers all inverse roots under the stated coupling bound. | The stochastic process construction and Python/Lean refinement are incomplete. Floating-point and pseudorandom draws are not certified. No monotonicity, unique inverse, relative approximation, or improved empirical performance is claimed. |

Here `n` is the number of species and `N` the number of sampled individuals
in a STAR gene tree. The iMAC simulation cost per replicate is
O(Σℓ(nℓ+mℓ)), with ideal random draws counted at unit cost. These are arithmetic
operation bounds; arbitrary-precision bit complexity is a separate issue.

These are partial research advances, not declarations that the broad catalogue
questions are settled. The papers and Lean statements identify their exact
hypotheses. The finite probability and tree models are concrete; a stochastic
model connection that is not mechanized is stated openly rather than encoded
as an added axiom.

## Prior work and exclusions

- [PR #13](https://github.com/vltanh/phylogenetics-open-questions/pull/13)
  already develops `than2013.4` and `allman2011-clades.8`. This batch does not
  repeat normalized MDC correction or the five-taxon caterpillar ideal.
- [PR #25](https://github.com/vltanh/phylogenetics-open-questions/pull/25)
  develops `allman2011-clades.1`, `gorecki2012-deep.1`, and `heled2012.1`.
  Those packages and their unresolved extensions were not selected again.
- The broad clade branch-length identifiability question
  `allman2011-clades.4` was considered but not pursued here: a general proof
  route was less concrete than the three selected constructions. No new
  result for that question is claimed.
- The STAR source already proves consistency for variable sampling schemes.
  The new computation averages **after restriction and reranking**, whereas
  the original multi-allele construction averages distances on the fully
  ranked gene tree. These are distinct operations.
- The iMAC moment calculation is a specialization/rederivation of established
  coalescent covariance theory. Guerra–Nielsen (2022) give a substantially
  more general treatment and implementation. Neither the tagged-pair
  covariances nor median-of-means are claimed as newly invented here.

Primary sources checked:

1. Allman, Degnan and Rhodes (2011),
   [Determining species tree topologies from clade probabilities under the coalescent](https://doi.org/10.1016/j.jtbi.2011.08.006),
   especially Theorem 6 and its ancestral-block exchange argument.
2. Helmkamp, Jewett and Rosenberg (2012),
   [Improvements to a class of distance matrix methods for inferring species trees from gene trees](https://doi.org/10.1089/cmb.2012.0042),
   especially the iMAC definition and approximation request in the discussion.
3. Allman, Degnan and Rhodes (2013),
   [Species tree inference by the STAR method and its generalizations](https://doi.org/10.1089/cmb.2012.0101),
   especially variable sampling schemes and finite-sample weighting.
4. Guerra and Nielsen (2022),
   [Covariance of pairwise differences on a multi-species coalescent tree and implications for FST](https://doi.org/10.1098/rstb.2020.0415),
   and the authors' [STCov implementation](https://github.com/gaguerra/STCov).
5. Aliatimis et al.,
   [Covariance decomposition for distance based species tree estimation](https://arxiv.org/abs/2506.16425),
   which studies covariance for GLASS, STEAC and METAL. It is not treated as
   an iMAC approximation result.

The literature check is a focused priority audit, not an exhaustive novelty
certification. The claimed additions require specialist review.

## Verification status

The user requested Lean proof drafts without requiring compilation. This
batch therefore performs mathematical/source review, independent exact
computations, statement/definition synchronization, submission-metadata
validation, and PDF inspection. **No Lean compilation, kernel verification,
axiom-dependency audit execution, or Palomar Comparator replay is claimed.**

Every numbered mathematical result has a paper-to-Lean map. Proof libraries
and Solutions contain no admitted proof commands or added axioms; independent
Challenge files contain the deliberate theorem placeholders used by the
submission format. Source scans do not establish elaboration or kernel
acceptance. The packages include commands for those later checks.

The three packages contain **71 matching Challenge/Solution targets**: 29 for
clade uncertainty, 17 for balanced STAR, and 25 for scalable iMAC. Canonical
definition and theorem-statement checks and official v0.4 metadata validation
passed. All paper PDFs were rendered and visually inspected. Submission
archives are byte-checked against their source files and include SHA-256
manifests; rebuild one with `python checks/package.py` from its directory.

| Package | Independent exact checks |
| --- | --- |
| Clade uncertainty | 20,409 tree/invariant cases through five taxa; 123 unequal-block swaps; 1,365 sign-DP cases; 38,814 rank thresholds. |
| Balanced STAR | 3,915 complete matrices and 16,515 pair comparisons against explicit pruning and representative enumeration; affine-obstruction and weighted-input checks. |
| Scalable iMAC | 100 exact pre/post-divergence moment laws using 1,444 coloured-mass states; eight Bernoulli confidence laws; twelve simulator structural cases. |

Each directory contains its paper source and PDF, Lean draft project,
independent Challenge and matching Solution, Comparator configuration,
`formalization.yaml`, computational checks, and a reproducible submission
archive. The archive is prepared for review and later verification; no
external Palomar submission or acceptance is claimed.
